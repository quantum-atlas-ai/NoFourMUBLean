import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_10.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_1_3_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.r T5_3.l.r suffix11666 = some suffix11667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.r T5_3.l.r ([6486850456495618] ++ tail) = some tail from by
      intro tail
      rfl) suffix11667
  | decide +kernel

theorem ok_root_9_1_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.l T4_1.r T5_3.l suffix11243 = some suffix11667 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_10.r T3_9.l T4_1.r T5_3.l suffix11244 = some suffix11667
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11574)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11422)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11271)
            · exact ok_root_9_1_3_b26_b0
            · exact ok_root_9_1_3_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11305)
            · exact ok_root_9_1_3_b26_b2
            · exact ok_root_9_1_3_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11356)
            · exact ok_root_9_1_3_b26_b4
            · exact ok_root_9_1_3_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11390)
            · exact ok_root_9_1_3_b26_b6
            · exact ok_root_9_1_3_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11438)
            · exact ok_root_9_1_3_b26_b8
            · exact ok_root_9_1_3_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11468)
            · exact ok_root_9_1_3_b26_b10
            · exact ok_root_9_1_3_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11508)
            · exact ok_root_9_1_3_b26_b12
            · exact ok_root_9_1_3_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11542)
            · exact ok_root_9_1_3_b26_b14
            · exact ok_root_9_1_3_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11634)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11598)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11575)
            · exact ok_root_9_1_3_b26_b16
            · exact ok_root_9_1_3_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11597)
            · exact ok_root_9_1_3_b26_b18
            · exact ok_root_9_1_3_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11599)
            · exact ok_root_9_1_3_b26_b20
            · exact ok_root_9_1_3_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11633)
            · exact ok_root_9_1_3_b26_b22
            · exact ok_root_9_1_3_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11635)
            · exact ok_root_9_1_3_b26_b24
            · exact ok_root_9_1_3_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11641)
            · exact ok_root_9_1_3_b26_b26
            · exact ok_root_9_1_3_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11643)
            · exact ok_root_9_1_3_b26_b28
            · exact ok_root_9_1_3_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11666)
            · exact ok_root_9_1_3_b26_b30
            · exact ok_root_9_1_3_b26_b31

theorem ok_root_9_1_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.l T4_1.r T5_3.r suffix11667 = some suffix11672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.l T4_1.r T5_3.r ([0, 2188854611238904246, 977861660312077874, 1810957223209419922, 636217009241621294] ++ tail) = some tail from by
      intro tail
      rfl) suffix11672
  | decide +kernel

theorem ok_root_9_1_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.r T4_1.l T5_3.l suffix11672 = some suffix11673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.r T4_1.l T5_3.l ([6178300374493770] ++ tail) = some tail from by
      intro tail
      rfl) suffix11673
  | decide +kernel

theorem ok_root_9_1_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.r T4_1.l T5_3.r suffix11673 = some suffix11674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.r T4_1.l T5_3.r ([5277242454215298] ++ tail) = some tail from by
      intro tail
      rfl) suffix11674
  | decide +kernel

theorem ok_root_9_1_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.r T4_1.r T5_3.l suffix11674 = some suffix11875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.r T4_1.r T5_3.l ([0, 5905475613002470, 4864212839696114, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 21, 4987005921044538, 6260438260001918, 456053663440054694, 6653391604738706, 5800738272086354, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 21, 21, 0, 491, 491, 491, 491, 491, 491, 491, 491, 5773938258725474, 21, 21, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 21, 21, 491, 491, 491, 491, 491, 491, 491, 491, 5791736579396730, 21, 5835373384070746, 21, 21, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 6451253843011434, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix11875
  | decide +kernel

theorem ok_root_9_1_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.r T4_1.r T5_3.r suffix11875 = some suffix11884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_10.r T3_9.r T4_1.r T5_3.r ([0, 1756412092402934750, 1414138305907385802, 563389757231523698, 1180171800644257354, 644076181923579914, 473256192621253022, 68618320767255746, 5642314716931730] ++ tail) = some tail from by
      intro tail
      rfl) suffix11884
  | decide +kernel

theorem ok_root_9_1_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add T4_1.v).add T5_3.v) T1_3 T2_10 T3_9 T4_1 T5_3 suffix9945 = some suffix11884 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_9 T4_1 T5_3 suffix9946 = some suffix11884
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11020)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10327)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9963)
            · exact ok_root_9_1_3_b0
            · exact ok_root_9_1_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10243)
            · exact ok_root_9_1_3_b2
            · exact ok_root_9_1_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10247)
            · exact ok_root_9_1_3_b4
            · exact ok_root_9_1_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10326)
            · exact ok_root_9_1_3_b6
            · exact ok_root_9_1_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10852)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10373)
            · exact ok_root_9_1_3_b8
            · exact ok_root_9_1_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10851)
            · exact ok_root_9_1_3_b10
            · exact ok_root_9_1_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10853)
            · exact ok_root_9_1_3_b12
            · exact ok_root_9_1_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11019)
            · exact ok_root_9_1_3_b14
            · exact ok_root_9_1_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11236)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11023)
            · exact ok_root_9_1_3_b16
            · exact ok_root_9_1_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11184)
            · exact ok_root_9_1_3_b18
            · exact ok_root_9_1_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11186)
            · exact ok_root_9_1_3_b20
            · exact ok_root_9_1_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11235)
            · exact ok_root_9_1_3_b22
            · exact ok_root_9_1_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11243)
            · exact ok_root_9_1_3_b24
            · exact ok_root_9_1_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11667)
            · exact ok_root_9_1_3_b26
            · exact ok_root_9_1_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11673)
            · exact ok_root_9_1_3_b28
            · exact ok_root_9_1_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
            · exact ok_root_9_1_3_b30
            · exact ok_root_9_1_3_b31

theorem ok_root_9_1_4 : run_root_9_1 T5_4 suffix11884 = some suffix11885 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11885
  | decide +kernel

theorem ok_root_9_1_5 : run_root_9_1 T5_5 suffix11885 = some suffix11885 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11885
  | decide +kernel

theorem ok_root_9_1_6 : run_root_9_1 T5_6 suffix11885 = some suffix11885 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11885
  | decide +kernel

theorem ok_root_9_1_7 : run_root_9_1 T5_7 suffix11885 = some suffix11885 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11885
  | decide +kernel

theorem ok_root_9_1_8 : run_root_9_1 T5_8 suffix11885 = some suffix11885 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11885
  | decide +kernel

theorem ok_root_9_1_9 : run_root_9_1 T5_9 suffix11885 = some suffix11885 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11885
  | decide +kernel

theorem ok_root_9_1_10 : run_root_9_1 T5_10 suffix11885 = some suffix11885 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11885
  | decide +kernel

theorem ok_root_9_1_11 : run_root_9_1 T5_11 suffix11885 = some suffix11885 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11885
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix5526 = some suffix11885 := by
  have h12 : allH [] run_root_9_1 suffix11885 = some suffix11885 := rfl
  have h11 := prepend (f := run_root_9_1) ok_root_9_1_11 h12
  have h10 := prepend (f := run_root_9_1) ok_root_9_1_10 h11
  have h9 := prepend (f := run_root_9_1) ok_root_9_1_9 h10
  have h8 := prepend (f := run_root_9_1) ok_root_9_1_8 h9
  have h7 := prepend (f := run_root_9_1) ok_root_9_1_7 h8
  have h6 := prepend (f := run_root_9_1) ok_root_9_1_6 h7
  have h5 := prepend (f := run_root_9_1) ok_root_9_1_5 h6
  have h4 := prepend (f := run_root_9_1) ok_root_9_1_4 h5
  have h3 := prepend (f := run_root_9_1) ok_root_9_1_3 h4
  have h2 := prepend (f := run_root_9_1) ok_root_9_1_2 h3
  have h1 := prepend (f := run_root_9_1) ok_root_9_1_1 h2
  have h0 := prepend (f := run_root_9_1) ok_root_9_1_0 h1
  exact h0

noncomputable def run_root_9_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add T4_2.v).add v.v) T1_3 T2_10 T3_9 T4_2 v

theorem ok_root_9_2_0 : run_root_9_2 T5_0 suffix11885 = some suffix11885 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11885
  | decide +kernel

theorem ok_root_9_2_1 : run_root_9_2 T5_1 suffix11885 = some suffix11887 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_1 ([0, 2039572085142108274] ++ tail) = some tail from by
      intro tail
      rfl) suffix11887
  | decide +kernel

theorem ok_root_9_2_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.l T4_2.l T5_2.l suffix11888 = some suffix11900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.l T4_2.l T5_2.l ([0, 3556497910153111850, 3557056461363317634, 13, 13, 2728618430912665382, 13, 2975507170044520594, 2904755794096204770, 3174831034623077162, 3575176413106719178, 2823013702592940802] ++ tail) = some tail from by
      intro tail
      rfl) suffix11900
  | decide +kernel

theorem ok_root_9_2_2_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.l suffix11901 = some suffix11902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.l ([4024485243910326242] ++ tail) = some tail from by
      intro tail
      rfl) suffix11902
  | decide +kernel

theorem ok_root_9_2_2_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.r suffix11902 = some suffix11903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.r ([4609249775174137250] ++ tail) = some tail from by
      intro tail
      rfl) suffix11903
  | decide +kernel

theorem ok_root_9_2_2_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.l suffix11903 = some suffix11903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11903
  | decide +kernel

theorem ok_root_9_2_2_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.r suffix11903 = some suffix11903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11903
  | decide +kernel

theorem ok_root_9_2_2_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.l suffix11903 = some suffix11904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.l ([3627992554866731186] ++ tail) = some tail from by
      intro tail
      rfl) suffix11904
  | decide +kernel

theorem ok_root_9_2_2_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.r suffix11904 = some suffix11905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.r ([4212844780722472762] ++ tail) = some tail from by
      intro tail
      rfl) suffix11905
  | decide +kernel

theorem ok_root_9_2_2_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.l suffix11905 = some suffix11905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11905
  | decide +kernel

theorem ok_root_9_2_2_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.r suffix11905 = some suffix11905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11905
  | decide +kernel

theorem ok_root_9_2_2_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.l suffix11905 = some suffix11906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.l ([4061120970650901178] ++ tail) = some tail from by
      intro tail
      rfl) suffix11906
  | decide +kernel

theorem ok_root_9_2_2_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.r suffix11906 = some suffix11907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.r ([4609847994710300906] ++ tail) = some tail from by
      intro tail
      rfl) suffix11907
  | decide +kernel

theorem ok_root_9_2_2_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.l suffix11907 = some suffix11907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11907
  | decide +kernel

theorem ok_root_9_2_2_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.r suffix11907 = some suffix11908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.r ([4610182005672507538] ++ tail) = some tail from by
      intro tail
      rfl) suffix11908
  | decide +kernel

theorem ok_root_9_2_2_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.l suffix11908 = some suffix11909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.l ([3619460344123009730] ++ tail) = some tail from by
      intro tail
      rfl) suffix11909
  | decide +kernel

theorem ok_root_9_2_2_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.r suffix11909 = some suffix11910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.r ([4258417338158103002] ++ tail) = some tail from by
      intro tail
      rfl) suffix11910
  | decide +kernel

theorem ok_root_9_2_2_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.l suffix11910 = some suffix11910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11910
  | decide +kernel

theorem ok_root_9_2_2_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.r suffix11910 = some suffix11911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.r ([4177660407915845946] ++ tail) = some tail from by
      intro tail
      rfl) suffix11911
  | decide +kernel

theorem ok_root_9_2_2_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.l suffix11911 = some suffix11944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.l ([0, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix11944
  | decide +kernel

theorem ok_root_9_2_2_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.r suffix11944 = some suffix11977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_2.l.l T5_2.r.r ([0, 635, 635, 635, 4608696291647734454, 635, 635, 635, 4608678544876430126, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 4338375074464153942, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix11977
  | decide +kernel

theorem ok_root_9_2_2_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.l suffix11977 = some suffix11978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.l ([3988790698418071002] ++ tail) = some tail from by
      intro tail
      rfl) suffix11978
  | decide +kernel

theorem ok_root_9_2_2_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.r suffix11978 = some suffix11979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_2.l.r T5_2.r.r ([4609865355606819534] ++ tail) = some tail from by
      intro tail
      rfl) suffix11979
  | decide +kernel

theorem ok_root_9_2_2_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.l suffix11979 = some suffix12004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.l ([0, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix12004
  | decide +kernel

theorem ok_root_9_2_2_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.r suffix12004 = some suffix12035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_2.l.l T5_2.r.r ([0, 635, 4194022224372958046, 635, 9, 4374438235516314770, 9, 491, 491, 635, 635, 491, 491, 635, 635, 635, 635, 635, 4239260453476827790, 635, 9, 4419667668527178686, 9, 635, 491, 635, 635, 491, 491, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix12035
  | decide +kernel

theorem ok_root_9_2_2_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.l suffix12035 = some suffix12036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.l ([3583238033536395050] ++ tail) = some tail from by
      intro tail
      rfl) suffix12036
  | decide +kernel

theorem ok_root_9_2_2_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.r suffix12036 = some suffix12037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_2.l.r T5_2.r.r ([4069274950229796130] ++ tail) = some tail from by
      intro tail
      rfl) suffix12037
  | decide +kernel

theorem ok_root_9_2_2_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.l suffix12037 = some suffix12070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.l ([0, 635, 635, 635, 635, 635, 635, 635, 635, 635, 91, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix12070
  | decide +kernel

theorem ok_root_9_2_2_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.r suffix12070 = some suffix12103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_2.l.l T5_2.r.r ([0, 635, 635, 635, 635, 491, 491, 635, 635, 91, 91, 635, 635, 91, 91, 635, 635, 635, 635, 635, 635, 635, 491, 635, 635, 91, 91, 635, 635, 491, 91, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix12103
  | decide +kernel

theorem ok_root_9_2_2_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.l suffix12103 = some suffix12104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.l ([3998338856738805882] ++ tail) = some tail from by
      intro tail
      rfl) suffix12104
  | decide +kernel

theorem ok_root_9_2_2_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.r suffix12104 = some suffix12105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_2.l.r T5_2.r.r ([4610419551757620754] ++ tail) = some tail from by
      intro tail
      rfl) suffix12105
  | decide +kernel

theorem ok_root_9_2_2_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.l suffix12105 = some suffix12136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.l ([0, 635, 491, 635, 635, 635, 491, 635, 635, 491, 635, 635, 635, 491, 635, 635, 635, 635, 635, 635, 491, 635, 635, 635, 491, 635, 635, 635, 491, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix12136
  | decide +kernel

theorem ok_root_9_2_2_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.r suffix12136 = some suffix12169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_2.l.l T5_2.r.r ([0, 491, 491, 635, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 635, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix12169
  | decide +kernel

theorem ok_root_9_2_2_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.l suffix12169 = some suffix12170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.l ([3556638647758686482] ++ tail) = some tail from by
      intro tail
      rfl) suffix12170
  | decide +kernel

theorem ok_root_9_2_2_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.r suffix12170 = some suffix12171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_2.l.r T5_2.r.r ([4069741142672848778] ++ tail) = some tail from by
      intro tail
      rfl) suffix12171
  | decide +kernel

theorem ok_root_9_2_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.l T4_2.l T5_2.r suffix11900 = some suffix12171 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_9.l T4_2.l T5_2.r suffix11901 = some suffix12171
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11911)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11905)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11903)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11902)
            · exact ok_root_9_2_2_b1_b0
            · exact ok_root_9_2_2_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11903)
            · exact ok_root_9_2_2_b1_b2
            · exact ok_root_9_2_2_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11904)
            · exact ok_root_9_2_2_b1_b4
            · exact ok_root_9_2_2_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11905)
            · exact ok_root_9_2_2_b1_b6
            · exact ok_root_9_2_2_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11906)
            · exact ok_root_9_2_2_b1_b8
            · exact ok_root_9_2_2_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11907)
            · exact ok_root_9_2_2_b1_b10
            · exact ok_root_9_2_2_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11909)
            · exact ok_root_9_2_2_b1_b12
            · exact ok_root_9_2_2_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11910)
            · exact ok_root_9_2_2_b1_b14
            · exact ok_root_9_2_2_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12037)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11944)
            · exact ok_root_9_2_2_b1_b16
            · exact ok_root_9_2_2_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11978)
            · exact ok_root_9_2_2_b1_b18
            · exact ok_root_9_2_2_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12004)
            · exact ok_root_9_2_2_b1_b20
            · exact ok_root_9_2_2_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12036)
            · exact ok_root_9_2_2_b1_b22
            · exact ok_root_9_2_2_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12105)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12070)
            · exact ok_root_9_2_2_b1_b24
            · exact ok_root_9_2_2_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12104)
            · exact ok_root_9_2_2_b1_b26
            · exact ok_root_9_2_2_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12136)
            · exact ok_root_9_2_2_b1_b28
            · exact ok_root_9_2_2_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12170)
            · exact ok_root_9_2_2_b1_b30
            · exact ok_root_9_2_2_b1_b31

theorem ok_root_9_2_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.l T4_2.r T5_2.l suffix12171 = some suffix12171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12171
  | decide +kernel

theorem ok_root_9_2_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.l T4_2.r T5_2.r suffix12171 = some suffix12172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.l T4_2.r T5_2.r ([3426069443457296082] ++ tail) = some tail from by
      intro tail
      rfl) suffix12172
  | decide +kernel

theorem ok_root_9_2_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.r T4_2.l T5_2.l suffix12172 = some suffix12174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.r T4_2.l T5_2.l ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix12174
  | decide +kernel

theorem ok_root_9_2_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.r T4_2.l T5_2.r suffix12174 = some suffix12245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.r T4_2.l T5_2.r ([0, 13, 3780437643701438554, 13, 3780877447974517322, 2983916235649050642, 0, 9, 491, 491, 13, 9, 9, 9, 491, 491, 635, 9, 3834032591201846626, 491, 9, 3645813439803893434, 3037158987526195106, 0, 491, 491, 635, 635, 491, 635, 13, 635, 491, 635, 491, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 13, 3619161277589661818, 13, 2839528369058187730, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix12245
  | decide +kernel

theorem ok_root_9_2_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.r T4_2.r T5_2.l suffix12245 = some suffix12245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_9.r T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12245
  | decide +kernel

theorem ok_root_9_2_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.r T4_2.r T5_2.r suffix12245 = some suffix12246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_9.r T4_2.r T5_2.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix12246
  | decide +kernel

theorem ok_root_9_2_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.l T4_2.l T5_2.l suffix12246 = some suffix12247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.l T4_2.l T5_2.l ([2814613433051770030] ++ tail) = some tail from by
      intro tail
      rfl) suffix12247
  | decide +kernel

theorem ok_root_9_2_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.l T4_2.l T5_2.r suffix12247 = some suffix12401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.l T4_2.l T5_2.r ([0, 3935579024151027142, 3934660572003441482, 3656126857155632526, 3970697572678376510, 5, 3520558138661018950, 0, 635, 91, 635, 635, 91, 635, 91, 91, 635, 91, 635, 635, 635, 635, 635, 635, 635, 91, 635, 635, 91, 635, 0, 91, 91, 635, 91, 91, 91, 635, 635, 91, 91, 91, 91, 91, 91, 635, 91, 91, 91, 635, 635, 91, 91, 635, 635, 91, 91, 635, 91, 91, 91, 635, 91, 4080168909184089094, 4205461103276202410, 0, 635, 491, 635, 635, 491, 635, 635, 491, 635, 491, 635, 635, 635, 491, 635, 635, 635, 635, 491, 635, 0, 91, 91, 491, 491, 491, 491, 491, 491, 91, 91, 635, 491, 491, 491, 491, 491, 491, 91, 491, 491, 491, 491, 491, 491, 91, 91, 491, 491, 491, 491, 491, 491, 3566221990417972130, 4133411661354801826, 2904818658725748614, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 635, 91, 91, 2634602264782331870, 0, 91, 91, 635, 491, 491, 491, 91, 91, 635, 491, 491, 491, 491, 491, 91, 491, 3656180346610785454] ++ tail) = some tail from by
      intro tail
      rfl) suffix12401
  | decide +kernel

theorem ok_root_9_2_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.l T4_2.r T5_2.l suffix12401 = some suffix12401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12401
  | decide +kernel

theorem ok_root_9_2_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.l T4_2.r T5_2.r suffix12401 = some suffix12401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.l T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12401
  | decide +kernel

theorem ok_root_9_2_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.r T4_2.l T5_2.l suffix12401 = some suffix12401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.r T4_2.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12401
  | decide +kernel

theorem ok_root_9_2_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.r T4_2.l T5_2.r suffix12401 = some suffix12435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.r T4_2.l T5_2.r ([0, 3817469194413522126, 2606937677476728166, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 3619653858303417018, 1011529015805235198, 3281637595772242626, 2724163801611157502] ++ tail) = some tail from by
      intro tail
      rfl) suffix12435
  | decide +kernel

theorem ok_root_9_2_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.r T4_2.r T5_2.l suffix12435 = some suffix12435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_9.r T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12435
  | decide +kernel

theorem ok_root_9_2_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.r T4_2.r T5_2.r suffix12435 = some suffix12435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_9.r T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12435
  | decide +kernel

theorem ok_root_9_2_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_9.l T4_2.l T5_2.l suffix12435 = some suffix12473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_9.l T4_2.l T5_2.l ([0, 2481197527482460130, 2706236771916350786, 3435371311191377330, 13, 2282317865240299274, 13, 2148213299045853882, 0, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 3310000596380772498, 1796931867428637330, 2913138471883213074, 1580759635046381074, 1562745348776923622, 3111666291814736454, 927236055277499506, 2588685785379972314, 1283522973809039298, 17, 504399762011175122, 2193178257731020706] ++ tail) = some tail from by
      intro tail
      rfl) suffix12473
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
