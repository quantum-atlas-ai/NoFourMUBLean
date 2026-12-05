import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_04.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.r T3_8.r T4_4.l T5_1.r suffix1652 = some suffix1652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.r T3_8.r T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1652
  | decide +kernel

theorem ok_root_8_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.r T3_8.r T4_4.r T5_1.l suffix1652 = some suffix1652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.r T3_8.r T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1652
  | decide +kernel

theorem ok_root_8_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.r T3_8.r T4_4.r T5_1.r suffix1652 = some suffix1652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.r T3_8.r T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1652
  | decide +kernel

theorem ok_root_8_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_8.v).add T4_4.v).add T5_1.v) T1_0 T2_4 T3_8 T4_4 T5_1 suffix1329 = some suffix1652 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_4 T3_8 T4_4 T5_1 suffix1330 = some suffix1652
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_8_4_1_b0
            · exact ok_root_8_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_8_4_1_b2
            · exact ok_root_8_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1336)
            · exact ok_root_8_4_1_b4
            · exact ok_root_8_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
            · exact ok_root_8_4_1_b6
            · exact ok_root_8_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
            · exact ok_root_8_4_1_b8
            · exact ok_root_8_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
            · exact ok_root_8_4_1_b10
            · exact ok_root_8_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
            · exact ok_root_8_4_1_b12
            · exact ok_root_8_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
            · exact ok_root_8_4_1_b14
            · exact ok_root_8_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_8_4_1_b16
            · exact ok_root_8_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
            · exact ok_root_8_4_1_b18
            · exact ok_root_8_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
            · exact ok_root_8_4_1_b20
            · exact ok_root_8_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1644)
            · exact ok_root_8_4_1_b22
            · exact ok_root_8_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
            · exact ok_root_8_4_1_b24
            · exact ok_root_8_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
            · exact ok_root_8_4_1_b26
            · exact ok_root_8_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1652)
            · exact ok_root_8_4_1_b28
            · exact ok_root_8_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1652)
            · exact ok_root_8_4_1_b30
            · exact ok_root_8_4_1_b31

theorem ok_root_8_4_2 : run_root_8_4 T5_2 suffix1652 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_4_3 : run_root_8_4 T5_3 suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_4_4 : run_root_8_4 T5_4 suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_4_5 : run_root_8_4 T5_5 suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_4_6 : run_root_8_4 T5_6 suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_4_7 : run_root_8_4 T5_7 suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_4_8 : run_root_8_4 T5_8 suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_4_9 : run_root_8_4 T5_9 suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_4_10 : run_root_8_4 T5_10 suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_4_11 : run_root_8_4 T5_11 suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix1207 = some suffix1653 := by
  have h12 : allH [] run_root_8_4 suffix1653 = some suffix1653 := rfl
  have h11 := prepend (f := run_root_8_4) ok_root_8_4_11 h12
  have h10 := prepend (f := run_root_8_4) ok_root_8_4_10 h11
  have h9 := prepend (f := run_root_8_4) ok_root_8_4_9 h10
  have h8 := prepend (f := run_root_8_4) ok_root_8_4_8 h9
  have h7 := prepend (f := run_root_8_4) ok_root_8_4_7 h8
  have h6 := prepend (f := run_root_8_4) ok_root_8_4_6 h7
  have h5 := prepend (f := run_root_8_4) ok_root_8_4_5 h6
  have h4 := prepend (f := run_root_8_4) ok_root_8_4_4 h5
  have h3 := prepend (f := run_root_8_4) ok_root_8_4_3 h4
  have h2 := prepend (f := run_root_8_4) ok_root_8_4_2 h3
  have h1 := prepend (f := run_root_8_4) ok_root_8_4_1 h2
  have h0 := prepend (f := run_root_8_4) ok_root_8_4_0 h1
  exact h0

theorem ok_root_8_5 : run_root_8 T4_5 suffix1653 = some suffix1655 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1655
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix1655 = some suffix1655 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1655
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix1655 = some suffix1655 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1655
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix1655 = some suffix1655 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1655
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix1655 = some suffix1655 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1655
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix1655 = some suffix1655 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1655
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix1655 = some suffix1655 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1655
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix392 = some suffix1655 := by
  have h12 : allH [] run_root_8 suffix1655 = some suffix1655 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_4.v).add T3_9.v).add v.v) T1_0 T2_4 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix1655 = some suffix1655 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1655
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix1655 = some suffix1655 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1655
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix1655 = some suffix1658 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1658
  | decide +kernel

noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_9.v).add T4_3.v).add v.v) T1_0 T2_4 T3_9 T4_3 v

theorem ok_root_9_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.l T4_3.l T5_0.l suffix1659 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.l T4_3.l T5_0.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_9_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.l T4_3.l T5_0.r suffix1660 = some suffix1661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.l T4_3.l T5_0.r ([3098484358727572338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1661
  | decide +kernel

theorem ok_root_9_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.l T4_3.r T5_0.l suffix1661 = some suffix1662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.l T4_3.r T5_0.l ([2873304857171741402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1662
  | decide +kernel

theorem ok_root_9_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.l T4_3.r T5_0.r suffix1662 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.l T4_3.r T5_0.r ([0, 3008412837888781106, 3134513464673819474, 2990398705181108914, 3125506454012136098, 13, 2927348259469900746, 3260614245491345834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_9_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.r T4_3.l T5_0.l suffix1670 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.r T4_3.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_9_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.r T4_3.l T5_0.r suffix1670 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.r T4_3.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_9_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.r T4_3.r T5_0.l suffix1670 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.r T4_3.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_9_3_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.r T4_3.r T5_0.r suffix1670 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.r T4_3.r T5_0.r ([2792346116241505302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_9_3_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.l T4_3.l T5_0.l suffix1671 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.l T4_3.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_9_3_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.l T4_3.l T5_0.r suffix1671 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.l T4_3.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_9_3_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.l T4_3.r T5_0.l suffix1671 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.l T4_3.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_9_3_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.l T4_3.r T5_0.r suffix1671 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.l T4_3.r T5_0.r ([3170542090079144234] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_9_3_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.r T4_3.l T5_0.l suffix1672 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.r T4_3.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_9_3_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.r T4_3.l T5_0.r suffix1672 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.r T4_3.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_9_3_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.r T4_3.r T5_0.l suffix1672 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.r T4_3.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_9_3_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.r T4_3.r T5_0.r suffix1672 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.r T4_3.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_9_3_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.l T4_3.l T5_0.l suffix1672 = some suffix1676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.l T4_3.l T5_0.l ([0, 17, 2341915783763217710, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1676
  | decide +kernel

theorem ok_root_9_3_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.l T4_3.l T5_0.r suffix1676 = some suffix1690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.l T4_3.l T5_0.r ([0, 17, 3134513319114062958, 17, 17, 17, 2621103330525052310, 2900624909694672230, 2215999429897363190, 2486847854820203830, 17, 17, 17, 3071814403562150950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1690
  | decide +kernel

theorem ok_root_9_3_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.l T4_3.r T5_0.l suffix1690 = some suffix1706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.l T4_3.r T5_0.l ([0, 2720182950587820970, 2594469205824981698, 13, 17, 13, 2081445876179798850, 2198266788018367458, 2027754489668864626, 2108608211340176058, 1802187515639655678, 1712476162353073146, 2972384263847954882, 2891530859606051010, 2639118106354912130, 2468386008897350266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1706
  | decide +kernel

theorem ok_root_9_3_0_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.l suffix1707 = some suffix1708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.l ([2873305037911952306] ++ tail) = some tail from by
      intro tail
      rfl) suffix1708
  | decide +kernel

theorem ok_root_9_3_0_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.r suffix1708 = some suffix1709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.r ([3080470320760265690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1709
  | decide +kernel

theorem ok_root_9_3_0_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.l suffix1709 = some suffix1710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.l ([2810316532966279938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1710
  | decide +kernel

theorem ok_root_9_3_0_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.r suffix1710 = some suffix1743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.r ([0, 3017420243159313170, 3134513627681352458, 3008413215359650442, 3143520955491830378, 2864297958941273066, 2981391343463308266, 2819262142695803786, 2954369891417901938, 3179549649540631106, 3269621470591109706, 3197564185204140466, 3296643171191572898, 3044441746643831570, 3134513576284248858, 3035434693116275362, 3134513687693634202, 275, 3107492072908602218, 275, 719, 275, 2882312237602233494, 275, 2846283629167946758, 275, 275, 275, 3350686383925004674, 275, 3125506402874645346, 275, 3116499340740430538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1743
  | decide +kernel

theorem ok_root_9_3_0_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.l suffix1743 = some suffix1744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.l ([2621103682268019966] ++ tail) = some tail from by
      intro tail
      rfl) suffix1744
  | decide +kernel

theorem ok_root_9_3_0_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.r suffix1744 = some suffix1745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.r ([2846283389412326710] ++ tail) = some tail from by
      intro tail
      rfl) suffix1745
  | decide +kernel

theorem ok_root_9_3_0_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.l suffix1745 = some suffix1746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.l ([2441267654314888222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1746
  | decide +kernel

theorem ok_root_9_3_0_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.r suffix1746 = some suffix1747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.r ([2702168535748828358] ++ tail) = some tail from by
      intro tail
      rfl) suffix1747
  | decide +kernel

theorem ok_root_9_3_0_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.l suffix1747 = some suffix1748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1748
  | decide +kernel

theorem ok_root_9_3_0_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.r suffix1748 = some suffix1749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.r ([3305650053213858394] ++ tail) = some tail from by
      intro tail
      rfl) suffix1749
  | decide +kernel

theorem ok_root_9_3_0_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.l suffix1749 = some suffix1750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.l ([3179549726590429514] ++ tail) = some tail from by
      intro tail
      rfl) suffix1750
  | decide +kernel

theorem ok_root_9_3_0_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.r suffix1750 = some suffix1751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.r ([3341679047432628554] ++ tail) = some tail from by
      intro tail
      rfl) suffix1751
  | decide +kernel

theorem ok_root_9_3_0_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.l suffix1751 = some suffix1752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1752
  | decide +kernel

theorem ok_root_9_3_0_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.r suffix1752 = some suffix1753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.r ([3143520638544223106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1753
  | decide +kernel

theorem ok_root_9_3_0_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.l suffix1753 = some suffix1754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.l ([2936355527159384762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1754
  | decide +kernel

theorem ok_root_9_3_0_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.r suffix1754 = some suffix1755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.r ([3089477674524990162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1755
  | decide +kernel

theorem ok_root_9_3_0_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.l suffix1755 = some suffix1788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1788
  | decide +kernel

theorem ok_root_9_3_0_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.r suffix1788 = some suffix1821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.r ([0, 275, 275, 275, 275, 275, 2720683427761233278, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1821
  | decide +kernel

theorem ok_root_9_3_0_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.l suffix1821 = some suffix1854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1854
  | decide +kernel

theorem ok_root_9_3_0_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.r suffix1854 = some suffix1887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1887
  | decide +kernel

theorem ok_root_9_3_0_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.l suffix1887 = some suffix1888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.l ([1964000443567423022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1888
  | decide +kernel

theorem ok_root_9_3_0_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.r suffix1888 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.r ([2306387772681756198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel

theorem ok_root_9_3_0_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.l suffix1889 = some suffix1920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 1793197908842995262, 13, 13, 275, 275, 275, 275, 275, 13, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1920
  | decide +kernel

theorem ok_root_9_3_0_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.r suffix1920 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 1883067591686569742, 2063176126666121022, 1766193903273221670, 1883049999575940910, 275, 275, 275, 275, 275, 2567209823431040590, 275, 2450054952081784358, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_9_3_0_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.l suffix1953 = some suffix1978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1978
  | decide +kernel

theorem ok_root_9_3_0_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.r suffix1978 = some suffix1979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.r ([3422743463514085938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1979
  | decide +kernel

theorem ok_root_9_3_0_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.l suffix1979 = some suffix2011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2011
  | decide +kernel

theorem ok_root_9_3_0_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.r suffix2011 = some suffix2044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2044
  | decide +kernel

theorem ok_root_9_3_0_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.l suffix2044 = some suffix2045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.l ([2819261782874192850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2045
  | decide +kernel

theorem ok_root_9_3_0_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.r suffix2045 = some suffix2046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.r ([3080470218393377846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2046
  | decide +kernel

theorem ok_root_9_3_0_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.l suffix2046 = some suffix2047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.l ([2675243729041124090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2047
  | decide +kernel

theorem ok_root_9_3_0_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.r suffix2047 = some suffix2080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 2945362495457656046, 275, 275, 275, 275, 275, 275, 3080470458232691586, 3179549469981473706, 275, 3134513619418225450, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2080
  | decide +kernel

theorem ok_root_9_3_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.l T4_3.r T5_0.r suffix1706 = some suffix2080 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_4.l T3_9.l T4_3.r T5_0.r suffix1707 = some suffix2080
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1747)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1708)
            · exact ok_root_9_3_0_b19_b0
            · exact ok_root_9_3_0_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1710)
            · exact ok_root_9_3_0_b19_b2
            · exact ok_root_9_3_0_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1744)
            · exact ok_root_9_3_0_b19_b4
            · exact ok_root_9_3_0_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1746)
            · exact ok_root_9_3_0_b19_b6
            · exact ok_root_9_3_0_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1751)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1748)
            · exact ok_root_9_3_0_b19_b8
            · exact ok_root_9_3_0_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1750)
            · exact ok_root_9_3_0_b19_b10
            · exact ok_root_9_3_0_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1752)
            · exact ok_root_9_3_0_b19_b12
            · exact ok_root_9_3_0_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
            · exact ok_root_9_3_0_b19_b14
            · exact ok_root_9_3_0_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1788)
            · exact ok_root_9_3_0_b19_b16
            · exact ok_root_9_3_0_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
            · exact ok_root_9_3_0_b19_b18
            · exact ok_root_9_3_0_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1888)
            · exact ok_root_9_3_0_b19_b20
            · exact ok_root_9_3_0_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1920)
            · exact ok_root_9_3_0_b19_b22
            · exact ok_root_9_3_0_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1978)
            · exact ok_root_9_3_0_b19_b24
            · exact ok_root_9_3_0_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2011)
            · exact ok_root_9_3_0_b19_b26
            · exact ok_root_9_3_0_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2045)
            · exact ok_root_9_3_0_b19_b28
            · exact ok_root_9_3_0_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2047)
            · exact ok_root_9_3_0_b19_b30
            · exact ok_root_9_3_0_b19_b31

theorem ok_root_9_3_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.r T4_3.l T5_0.l suffix2080 = some suffix2080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.r T4_3.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2080
  | decide +kernel

theorem ok_root_9_3_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.r T4_3.l T5_0.r suffix2080 = some suffix2081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.r T4_3.l T5_0.r ([2315473905487191126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2081
  | decide +kernel

theorem ok_root_9_3_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.r T4_3.r T5_0.l suffix2081 = some suffix2082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.r T4_3.r T5_0.l ([1441925934404357034] ++ tail) = some tail from by
      intro tail
      rfl) suffix2082
  | decide +kernel

theorem ok_root_9_3_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.r T4_3.r T5_0.r suffix2082 = some suffix2094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.r T4_3.r T5_0.r ([0, 13, 2279155660761710022, 13, 2828269145362545734, 1955652204937354718, 1370242173908405694, 1478113061490515750, 2449966922943561142, 2621648319654403254, 2216184430531124342, 2459070939350965646] ++ tail) = some tail from by
      intro tail
      rfl) suffix2094
  | decide +kernel

theorem ok_root_9_3_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.l T4_3.l T5_0.l suffix2094 = some suffix2095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.l T4_3.l T5_0.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2095
  | decide +kernel

theorem ok_root_9_3_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.l T4_3.l T5_0.r suffix2095 = some suffix2096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.l T4_3.l T5_0.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2096
  | decide +kernel

theorem ok_root_9_3_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.l T4_3.r T5_0.l suffix2096 = some suffix2097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.l T4_3.r T5_0.l ([2945362160066447242] ++ tail) = some tail from by
      intro tail
      rfl) suffix2097
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_04
