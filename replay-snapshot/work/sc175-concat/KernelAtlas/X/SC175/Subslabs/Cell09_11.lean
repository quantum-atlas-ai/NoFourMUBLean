import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell09_11
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_11.v).add v.v) T1_9 T2_11 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix7 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix7 = some suffix26 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix26 = some suffix89 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix89 = some suffix241 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix241 = some suffix289 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix289 = some suffix304 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix304 = some suffix330 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_11.v).add T3_7.v).add v.v) T1_9 T2_11 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix330 = some suffix330 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix330 = some suffix330 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix330 = some suffix330 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix330 = some suffix330 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix330 = some suffix333 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix333 = some suffix536 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix536 = some suffix644 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix644 = some suffix645 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix645 = some suffix645 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix645 = some suffix645 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix645 = some suffix645 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix645 = some suffix645 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix330 = some suffix645 := by
  have h12 : allH [] run_root_7 suffix645 = some suffix645 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

private theorem ok_root_8 : run_root T3_8 suffix645 = some suffix671 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix671 = some suffix710 := by decide +kernel

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_11.v).add T3_10.v).add v.v) T1_9 T2_11 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix710 = some suffix711 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix711 = some suffix714 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix714 = some suffix717 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix717 = some suffix720 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix720 = some suffix741 := by decide +kernel

private noncomputable def run_root_10_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_10.v).add T4_5.v).add v.v) T1_9 T2_11 T3_10 T4_5 v

private theorem ok_root_10_5_0 : run_root_10_5 T5_0 suffix741 = some suffix741 := by decide +kernel

private theorem ok_root_10_5_1 : run_root_10_5 T5_1 suffix741 = some suffix741 := by decide +kernel

private theorem ok_root_10_5_2 : run_root_10_5 T5_2 suffix741 = some suffix741 := by decide +kernel

private theorem ok_root_10_5_3 : run_root_10_5 T5_3 suffix741 = some suffix741 := by decide +kernel

private theorem ok_root_10_5_4 : run_root_10_5 T5_4 suffix741 = some suffix741 := by decide +kernel

private theorem ok_root_10_5_5 : run_root_10_5 T5_5 suffix741 = some suffix742 := by decide +kernel

private theorem ok_root_10_5_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_9.l T2_11.l T3_10.l T4_5.l T5_6.l suffix743 = some suffix745 := by decide +kernel

private theorem ok_root_10_5_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_9.l T2_11.l T3_10.l T4_5.l T5_6.r suffix745 = some suffix874 := by decide +kernel

private theorem ok_root_10_5_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_9.l T2_11.l T3_10.l T4_5.r T5_6.l suffix874 = some suffix875 := by decide +kernel

private theorem ok_root_10_5_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_9.l T2_11.l T3_10.l T4_5.r T5_6.r suffix875 = some suffix1058 := by decide +kernel

private theorem ok_root_10_5_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_9.l T2_11.l T3_10.r T4_5.l T5_6.l suffix1058 = some suffix1059 := by decide +kernel

private theorem ok_root_10_5_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_9.l T2_11.l T3_10.r T4_5.l T5_6.r suffix1059 = some suffix1178 := by decide +kernel

private theorem ok_root_10_5_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_9.l T2_11.l T3_10.r T4_5.r T5_6.l suffix1178 = some suffix1179 := by decide +kernel

private theorem ok_root_10_5_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_9.l T2_11.l T3_10.r T4_5.r T5_6.r suffix1179 = some suffix1352 := by decide +kernel

private theorem ok_root_10_5_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_9.l T2_11.r T3_10.l T4_5.l T5_6.l suffix1352 = some suffix1353 := by decide +kernel

private theorem ok_root_10_5_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_9.l T2_11.r T3_10.l T4_5.l T5_6.r suffix1353 = some suffix1390 := by decide +kernel

private theorem ok_root_10_5_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_9.l T2_11.r T3_10.l T4_5.r T5_6.l suffix1390 = some suffix1390 := by decide +kernel

private theorem ok_root_10_5_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_9.l T2_11.r T3_10.l T4_5.r T5_6.r suffix1390 = some suffix1469 := by decide +kernel

private theorem ok_root_10_5_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_9.l T2_11.r T3_10.r T4_5.l T5_6.l suffix1469 = some suffix1470 := by decide +kernel

private theorem ok_root_10_5_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_9.l T2_11.r T3_10.r T4_5.l T5_6.r suffix1470 = some suffix1518 := by decide +kernel

private theorem ok_root_10_5_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_9.l T2_11.r T3_10.r T4_5.r T5_6.l suffix1518 = some suffix1518 := by decide +kernel

private theorem ok_root_10_5_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_9.l T2_11.r T3_10.r T4_5.r T5_6.r suffix1518 = some suffix1615 := by decide +kernel

private theorem ok_root_10_5_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_9.r T2_11.l T3_10.l T4_5.l T5_6.l suffix1615 = some suffix1615 := by decide +kernel

private theorem ok_root_10_5_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_9.r T2_11.l T3_10.l T4_5.l T5_6.r suffix1615 = some suffix1616 := by decide +kernel

private theorem ok_root_10_5_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_9.r T2_11.l T3_10.l T4_5.r T5_6.l suffix1616 = some suffix1616 := by decide +kernel

private theorem ok_root_10_5_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_9.r T2_11.l T3_10.l T4_5.r T5_6.r suffix1616 = some suffix1617 := by decide +kernel

private theorem ok_root_10_5_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_9.r T2_11.l T3_10.r T4_5.l T5_6.l suffix1617 = some suffix1617 := by decide +kernel

private theorem ok_root_10_5_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_9.r T2_11.l T3_10.r T4_5.l T5_6.r suffix1617 = some suffix1618 := by decide +kernel

private theorem ok_root_10_5_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_9.r T2_11.l T3_10.r T4_5.r T5_6.l suffix1618 = some suffix1618 := by decide +kernel

private theorem ok_root_10_5_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_9.r T2_11.l T3_10.r T4_5.r T5_6.r suffix1618 = some suffix1619 := by decide +kernel

private theorem ok_root_10_5_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_9.r T2_11.r T3_10.l T4_5.l T5_6.l suffix1619 = some suffix1619 := by decide +kernel

private theorem ok_root_10_5_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_9.r T2_11.r T3_10.l T4_5.l T5_6.r suffix1619 = some suffix1620 := by decide +kernel

private theorem ok_root_10_5_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_9.r T2_11.r T3_10.l T4_5.r T5_6.l suffix1620 = some suffix1620 := by decide +kernel

private theorem ok_root_10_5_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_9.r T2_11.r T3_10.l T4_5.r T5_6.r suffix1620 = some suffix1621 := by decide +kernel

private theorem ok_root_10_5_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_9.r T2_11.r T3_10.r T4_5.l T5_6.l suffix1621 = some suffix1621 := by decide +kernel

private theorem ok_root_10_5_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_9.r T2_11.r T3_10.r T4_5.l T5_6.r suffix1621 = some suffix1622 := by decide +kernel

private theorem ok_root_10_5_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_9.r T2_11.r T3_10.r T4_5.r T5_6.l suffix1622 = some suffix1622 := by decide +kernel

private theorem ok_root_10_5_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_9.r T2_11.r T3_10.r T4_5.r T5_6.r suffix1622 = some suffix1623 := by decide +kernel

private theorem ok_root_10_5_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_10.v).add T4_5.v).add T5_6.v) T1_9 T2_11 T3_10 T4_5 T5_6 suffix742 = some suffix1623 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_11 T3_10 T4_5 T5_6 suffix743 = some suffix1623
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1615)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1352)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix745)
            · exact ok_root_10_5_6_b0
            · exact ok_root_10_5_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix875)
            · exact ok_root_10_5_6_b2
            · exact ok_root_10_5_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1059)
            · exact ok_root_10_5_6_b4
            · exact ok_root_10_5_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
            · exact ok_root_10_5_6_b6
            · exact ok_root_10_5_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1353)
            · exact ok_root_10_5_6_b8
            · exact ok_root_10_5_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
            · exact ok_root_10_5_6_b10
            · exact ok_root_10_5_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1470)
            · exact ok_root_10_5_6_b12
            · exact ok_root_10_5_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
            · exact ok_root_10_5_6_b14
            · exact ok_root_10_5_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1615)
            · exact ok_root_10_5_6_b16
            · exact ok_root_10_5_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1616)
            · exact ok_root_10_5_6_b18
            · exact ok_root_10_5_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
            · exact ok_root_10_5_6_b20
            · exact ok_root_10_5_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
            · exact ok_root_10_5_6_b22
            · exact ok_root_10_5_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
            · exact ok_root_10_5_6_b24
            · exact ok_root_10_5_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
            · exact ok_root_10_5_6_b26
            · exact ok_root_10_5_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
            · exact ok_root_10_5_6_b28
            · exact ok_root_10_5_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
            · exact ok_root_10_5_6_b30
            · exact ok_root_10_5_6_b31

private theorem ok_root_10_5_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.l T4_5.l T5_7.l suffix1624 = some suffix1698 := by decide +kernel

private theorem ok_root_10_5_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.l T4_5.l T5_7.r suffix1698 = some suffix1699 := by decide +kernel

private theorem ok_root_10_5_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.l T4_5.r T5_7.l suffix1699 = some suffix1939 := by decide +kernel

private theorem ok_root_10_5_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.l T4_5.r T5_7.r suffix1939 = some suffix1946 := by decide +kernel

private theorem ok_root_10_5_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.r T4_5.l T5_7.l suffix1946 = some suffix1995 := by decide +kernel

private theorem ok_root_10_5_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.r T4_5.l T5_7.r suffix1995 = some suffix1996 := by decide +kernel

private theorem ok_root_10_5_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.r T4_5.r T5_7.l suffix1996 = some suffix2213 := by decide +kernel

private theorem ok_root_10_5_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.r T4_5.r T5_7.r suffix2213 = some suffix2214 := by decide +kernel

private theorem ok_root_10_5_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.l T4_5.l T5_7.l suffix2214 = some suffix2337 := by decide +kernel

private theorem ok_root_10_5_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.l T4_5.l T5_7.r suffix2337 = some suffix2343 := by decide +kernel

private theorem ok_root_10_5_7_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.l suffix2344 = some suffix2369 := by decide +kernel

private theorem ok_root_10_5_7_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.r suffix2369 = some suffix2392 := by decide +kernel

private theorem ok_root_10_5_7_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.l suffix2392 = some suffix2414 := by decide +kernel

private theorem ok_root_10_5_7_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.r suffix2414 = some suffix2438 := by decide +kernel

private theorem ok_root_10_5_7_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.l suffix2438 = some suffix2471 := by decide +kernel

private theorem ok_root_10_5_7_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.r suffix2471 = some suffix2504 := by decide +kernel

private theorem ok_root_10_5_7_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.l suffix2504 = some suffix2537 := by decide +kernel

private theorem ok_root_10_5_7_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.r suffix2537 = some suffix2570 := by decide +kernel

private theorem ok_root_10_5_7_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.l suffix2570 = some suffix2571 := by decide +kernel

private theorem ok_root_10_5_7_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.r suffix2571 = some suffix2582 := by decide +kernel

private theorem ok_root_10_5_7_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.l suffix2582 = some suffix2583 := by decide +kernel

private theorem ok_root_10_5_7_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.r suffix2583 = some suffix2602 := by decide +kernel

private theorem ok_root_10_5_7_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.l suffix2602 = some suffix2633 := by decide +kernel

private theorem ok_root_10_5_7_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.r suffix2633 = some suffix2666 := by decide +kernel

private theorem ok_root_10_5_7_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.l suffix2666 = some suffix2691 := by decide +kernel

private theorem ok_root_10_5_7_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.r suffix2691 = some suffix2724 := by decide +kernel

private theorem ok_root_10_5_7_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.l suffix2724 = some suffix2725 := by decide +kernel

private theorem ok_root_10_5_7_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.r suffix2725 = some suffix2726 := by decide +kernel

private theorem ok_root_10_5_7_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.l suffix2726 = some suffix2727 := by decide +kernel

private theorem ok_root_10_5_7_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.r suffix2727 = some suffix2728 := by decide +kernel

private theorem ok_root_10_5_7_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.l suffix2728 = some suffix2752 := by decide +kernel

private theorem ok_root_10_5_7_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.r suffix2752 = some suffix2776 := by decide +kernel

private theorem ok_root_10_5_7_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.l suffix2776 = some suffix2794 := by decide +kernel

private theorem ok_root_10_5_7_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.r suffix2794 = some suffix2817 := by decide +kernel

private theorem ok_root_10_5_7_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.l suffix2817 = some suffix2818 := by decide +kernel

private theorem ok_root_10_5_7_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.r suffix2818 = some suffix2819 := by decide +kernel

private theorem ok_root_10_5_7_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.l suffix2819 = some suffix2819 := by decide +kernel

private theorem ok_root_10_5_7_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.r suffix2819 = some suffix2820 := by decide +kernel

private theorem ok_root_10_5_7_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.l suffix2820 = some suffix2831 := by decide +kernel

private theorem ok_root_10_5_7_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.r suffix2831 = some suffix2852 := by decide +kernel

private theorem ok_root_10_5_7_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.l suffix2852 = some suffix2859 := by decide +kernel

private theorem ok_root_10_5_7_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.r suffix2859 = some suffix2881 := by decide +kernel

private theorem ok_root_10_5_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.l T4_5.r T5_7.l suffix2343 = some suffix2881 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_11.r T3_10.l T4_5.r T5_7.l suffix2344 = some suffix2881
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2570)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2438)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2369)
            · exact ok_root_10_5_7_b10_b0
            · exact ok_root_10_5_7_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_10_5_7_b10_b2
            · exact ok_root_10_5_7_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2471)
            · exact ok_root_10_5_7_b10_b4
            · exact ok_root_10_5_7_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
            · exact ok_root_10_5_7_b10_b6
            · exact ok_root_10_5_7_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2571)
            · exact ok_root_10_5_7_b10_b8
            · exact ok_root_10_5_7_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
            · exact ok_root_10_5_7_b10_b10
            · exact ok_root_10_5_7_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2633)
            · exact ok_root_10_5_7_b10_b12
            · exact ok_root_10_5_7_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
            · exact ok_root_10_5_7_b10_b14
            · exact ok_root_10_5_7_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2817)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2725)
            · exact ok_root_10_5_7_b10_b16
            · exact ok_root_10_5_7_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2727)
            · exact ok_root_10_5_7_b10_b18
            · exact ok_root_10_5_7_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2752)
            · exact ok_root_10_5_7_b10_b20
            · exact ok_root_10_5_7_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2794)
            · exact ok_root_10_5_7_b10_b22
            · exact ok_root_10_5_7_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2818)
            · exact ok_root_10_5_7_b10_b24
            · exact ok_root_10_5_7_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2819)
            · exact ok_root_10_5_7_b10_b26
            · exact ok_root_10_5_7_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2831)
            · exact ok_root_10_5_7_b10_b28
            · exact ok_root_10_5_7_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2859)
            · exact ok_root_10_5_7_b10_b30
            · exact ok_root_10_5_7_b10_b31

private theorem ok_root_10_5_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.l T4_5.r T5_7.r suffix2881 = some suffix3016 := by decide +kernel

private theorem ok_root_10_5_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.r T4_5.l T5_7.l suffix3016 = some suffix3147 := by decide +kernel

private theorem ok_root_10_5_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.r T4_5.l T5_7.r suffix3147 = some suffix3156 := by decide +kernel

private theorem ok_root_10_5_7_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.l T3_10.r.l T4_5.r.l T5_7.l.l suffix3157 = some suffix3190 := by decide +kernel

private theorem ok_root_10_5_7_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.l T3_10.r.l T4_5.r.l T5_7.l.r suffix3190 = some suffix3223 := by decide +kernel

private theorem ok_root_10_5_7_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.l T3_10.r.l T4_5.r.r T5_7.l.l suffix3223 = some suffix3256 := by decide +kernel

private theorem ok_root_10_5_7_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.l T3_10.r.l T4_5.r.r T5_7.l.r suffix3256 = some suffix3289 := by decide +kernel

private theorem ok_root_10_5_7_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.l T3_10.r.r T4_5.r.l T5_7.l.l suffix3289 = some suffix3290 := by decide +kernel

private theorem ok_root_10_5_7_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.l T3_10.r.r T4_5.r.l T5_7.l.r suffix3290 = some suffix3291 := by decide +kernel

private theorem ok_root_10_5_7_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.l T3_10.r.r T4_5.r.r T5_7.l.l suffix3291 = some suffix3292 := by decide +kernel

private theorem ok_root_10_5_7_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.l T3_10.r.r T4_5.r.r T5_7.l.r suffix3292 = some suffix3293 := by decide +kernel

private theorem ok_root_10_5_7_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.r T3_10.r.l T4_5.r.l T5_7.l.l suffix3293 = some suffix3326 := by decide +kernel

private theorem ok_root_10_5_7_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.r T3_10.r.l T4_5.r.l T5_7.l.r suffix3326 = some suffix3359 := by decide +kernel

private theorem ok_root_10_5_7_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.r T3_10.r.l T4_5.r.r T5_7.l.l suffix3359 = some suffix3392 := by decide +kernel

private theorem ok_root_10_5_7_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.r T3_10.r.l T4_5.r.r T5_7.l.r suffix3392 = some suffix3425 := by decide +kernel

private theorem ok_root_10_5_7_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.r T3_10.r.r T4_5.r.l T5_7.l.l suffix3425 = some suffix3426 := by decide +kernel

private theorem ok_root_10_5_7_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.r T3_10.r.r T4_5.r.l T5_7.l.r suffix3426 = some suffix3427 := by decide +kernel

private theorem ok_root_10_5_7_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_11.r.r T3_10.r.r T4_5.r.r T5_7.l.l suffix3427 = some suffix3428 := by decide +kernel

private theorem ok_root_10_5_7_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_11.r.r T3_10.r.r T4_5.r.r T5_7.l.r suffix3428 = some suffix3429 := by decide +kernel

private theorem ok_root_10_5_7_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.l T3_10.r.l T4_5.r.l T5_7.l.l suffix3429 = some suffix3462 := by decide +kernel

private theorem ok_root_10_5_7_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.l T3_10.r.l T4_5.r.l T5_7.l.r suffix3462 = some suffix3494 := by decide +kernel

private theorem ok_root_10_5_7_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.l T3_10.r.l T4_5.r.r T5_7.l.l suffix3494 = some suffix3526 := by decide +kernel

private theorem ok_root_10_5_7_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.l T3_10.r.l T4_5.r.r T5_7.l.r suffix3526 = some suffix3559 := by decide +kernel

private theorem ok_root_10_5_7_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.l T3_10.r.r T4_5.r.l T5_7.l.l suffix3559 = some suffix3560 := by decide +kernel

private theorem ok_root_10_5_7_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.l T3_10.r.r T4_5.r.l T5_7.l.r suffix3560 = some suffix3561 := by decide +kernel

private theorem ok_root_10_5_7_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.l T3_10.r.r T4_5.r.r T5_7.l.l suffix3561 = some suffix3562 := by decide +kernel

private theorem ok_root_10_5_7_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.l T3_10.r.r T4_5.r.r T5_7.l.r suffix3562 = some suffix3563 := by decide +kernel

private theorem ok_root_10_5_7_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.r T3_10.r.l T4_5.r.l T5_7.l.l suffix3563 = some suffix3587 := by decide +kernel

private theorem ok_root_10_5_7_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.r T3_10.r.l T4_5.r.l T5_7.l.r suffix3587 = some suffix3620 := by decide +kernel

private theorem ok_root_10_5_7_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.r T3_10.r.l T4_5.r.r T5_7.l.l suffix3620 = some suffix3646 := by decide +kernel

private theorem ok_root_10_5_7_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.r T3_10.r.l T4_5.r.r T5_7.l.r suffix3646 = some suffix3679 := by decide +kernel

private theorem ok_root_10_5_7_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.r T3_10.r.r T4_5.r.l T5_7.l.l suffix3679 = some suffix3680 := by decide +kernel

private theorem ok_root_10_5_7_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.r T3_10.r.r T4_5.r.l T5_7.l.r suffix3680 = some suffix3681 := by decide +kernel

private theorem ok_root_10_5_7_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.r T3_10.r.r T4_5.r.r T5_7.l.l suffix3681 = some suffix3682 := by decide +kernel

private theorem ok_root_10_5_7_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.r T3_10.r.r T4_5.r.r T5_7.l.r suffix3682 = some suffix3683 := by decide +kernel

private theorem ok_root_10_5_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.r T4_5.r T5_7.l suffix3156 = some suffix3683 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_11.r T3_10.r T4_5.r T5_7.l suffix3157 = some suffix3683
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3190)
            · exact ok_root_10_5_7_b14_b0
            · exact ok_root_10_5_7_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3256)
            · exact ok_root_10_5_7_b14_b2
            · exact ok_root_10_5_7_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3290)
            · exact ok_root_10_5_7_b14_b4
            · exact ok_root_10_5_7_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3292)
            · exact ok_root_10_5_7_b14_b6
            · exact ok_root_10_5_7_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3326)
            · exact ok_root_10_5_7_b14_b8
            · exact ok_root_10_5_7_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3392)
            · exact ok_root_10_5_7_b14_b10
            · exact ok_root_10_5_7_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3426)
            · exact ok_root_10_5_7_b14_b12
            · exact ok_root_10_5_7_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3428)
            · exact ok_root_10_5_7_b14_b14
            · exact ok_root_10_5_7_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3462)
            · exact ok_root_10_5_7_b14_b16
            · exact ok_root_10_5_7_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
            · exact ok_root_10_5_7_b14_b18
            · exact ok_root_10_5_7_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
            · exact ok_root_10_5_7_b14_b20
            · exact ok_root_10_5_7_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3562)
            · exact ok_root_10_5_7_b14_b22
            · exact ok_root_10_5_7_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3587)
            · exact ok_root_10_5_7_b14_b24
            · exact ok_root_10_5_7_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3646)
            · exact ok_root_10_5_7_b14_b26
            · exact ok_root_10_5_7_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3680)
            · exact ok_root_10_5_7_b14_b28
            · exact ok_root_10_5_7_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
            · exact ok_root_10_5_7_b14_b30
            · exact ok_root_10_5_7_b14_b31

private theorem ok_root_10_5_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.r T4_5.r T5_7.r suffix3683 = some suffix3804 := by decide +kernel

private theorem ok_root_10_5_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.l T4_5.l T5_7.l suffix3804 = some suffix3805 := by decide +kernel

private theorem ok_root_10_5_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.l T4_5.l T5_7.r suffix3805 = some suffix3805 := by decide +kernel

private theorem ok_root_10_5_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.l T4_5.r T5_7.l suffix3805 = some suffix3806 := by decide +kernel

private theorem ok_root_10_5_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.l T4_5.r T5_7.r suffix3806 = some suffix3806 := by decide +kernel

private theorem ok_root_10_5_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.r T4_5.l T5_7.l suffix3806 = some suffix3807 := by decide +kernel

private theorem ok_root_10_5_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.r T4_5.l T5_7.r suffix3807 = some suffix3807 := by decide +kernel

private theorem ok_root_10_5_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.r T4_5.r T5_7.l suffix3807 = some suffix3808 := by decide +kernel

private theorem ok_root_10_5_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.r T4_5.r T5_7.r suffix3808 = some suffix3809 := by decide +kernel

private theorem ok_root_10_5_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.l T4_5.l T5_7.l suffix3809 = some suffix3810 := by decide +kernel

private theorem ok_root_10_5_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.l T4_5.l T5_7.r suffix3810 = some suffix3811 := by decide +kernel

private theorem ok_root_10_5_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.l T4_5.r T5_7.l suffix3811 = some suffix3818 := by decide +kernel

private theorem ok_root_10_5_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.l T4_5.r T5_7.r suffix3818 = some suffix3819 := by decide +kernel

private theorem ok_root_10_5_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.r T4_5.l T5_7.l suffix3819 = some suffix3826 := by decide +kernel

private theorem ok_root_10_5_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.r T4_5.l T5_7.r suffix3826 = some suffix3827 := by decide +kernel

private theorem ok_root_10_5_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.r T4_5.r T5_7.l suffix3827 = some suffix3844 := by decide +kernel

private theorem ok_root_10_5_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.r T4_5.r T5_7.r suffix3844 = some suffix3855 := by decide +kernel

private theorem ok_root_10_5_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_10.v).add T4_5.v).add T5_7.v) T1_9 T2_11 T3_10 T4_5 T5_7 suffix1623 = some suffix3855 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_11 T3_10 T4_5 T5_7 suffix1624 = some suffix3855
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3804)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2214)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
            · exact ok_root_10_5_7_b0
            · exact ok_root_10_5_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1939)
            · exact ok_root_10_5_7_b2
            · exact ok_root_10_5_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1995)
            · exact ok_root_10_5_7_b4
            · exact ok_root_10_5_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2213)
            · exact ok_root_10_5_7_b6
            · exact ok_root_10_5_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
            · exact ok_root_10_5_7_b8
            · exact ok_root_10_5_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2881)
            · exact ok_root_10_5_7_b10
            · exact ok_root_10_5_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
            · exact ok_root_10_5_7_b12
            · exact ok_root_10_5_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3683)
            · exact ok_root_10_5_7_b14
            · exact ok_root_10_5_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3809)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3805)
            · exact ok_root_10_5_7_b16
            · exact ok_root_10_5_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3806)
            · exact ok_root_10_5_7_b18
            · exact ok_root_10_5_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3807)
            · exact ok_root_10_5_7_b20
            · exact ok_root_10_5_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3808)
            · exact ok_root_10_5_7_b22
            · exact ok_root_10_5_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3819)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
            · exact ok_root_10_5_7_b24
            · exact ok_root_10_5_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
            · exact ok_root_10_5_7_b26
            · exact ok_root_10_5_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3826)
            · exact ok_root_10_5_7_b28
            · exact ok_root_10_5_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3844)
            · exact ok_root_10_5_7_b30
            · exact ok_root_10_5_7_b31

private theorem ok_root_10_5_8 : run_root_10_5 T5_8 suffix3855 = some suffix3861 := by decide +kernel

private theorem ok_root_10_5_9 : run_root_10_5 T5_9 suffix3861 = some suffix3862 := by decide +kernel

private theorem ok_root_10_5_10 : run_root_10_5 T5_10 suffix3862 = some suffix3863 := by decide +kernel

private theorem ok_root_10_5_11 : run_root_10_5 T5_11 suffix3863 = some suffix3863 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix741 = some suffix3863 := by
  have h12 : allH [] run_root_10_5 suffix3863 = some suffix3863 := rfl
  have h11 := prepend (f := run_root_10_5) ok_root_10_5_11 h12
  have h10 := prepend (f := run_root_10_5) ok_root_10_5_10 h11
  have h9 := prepend (f := run_root_10_5) ok_root_10_5_9 h10
  have h8 := prepend (f := run_root_10_5) ok_root_10_5_8 h9
  have h7 := prepend (f := run_root_10_5) ok_root_10_5_7 h8
  have h6 := prepend (f := run_root_10_5) ok_root_10_5_6 h7
  have h5 := prepend (f := run_root_10_5) ok_root_10_5_5 h6
  have h4 := prepend (f := run_root_10_5) ok_root_10_5_4 h5
  have h3 := prepend (f := run_root_10_5) ok_root_10_5_3 h4
  have h2 := prepend (f := run_root_10_5) ok_root_10_5_2 h3
  have h1 := prepend (f := run_root_10_5) ok_root_10_5_1 h2
  have h0 := prepend (f := run_root_10_5) ok_root_10_5_0 h1
  exact h0

private noncomputable def run_root_10_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_10.v).add T4_6.v).add v.v) T1_9 T2_11 T3_10 T4_6 v

private theorem ok_root_10_6_0 : run_root_10_6 T5_0 suffix3863 = some suffix3863 := by decide +kernel

private theorem ok_root_10_6_1 : run_root_10_6 T5_1 suffix3863 = some suffix3863 := by decide +kernel

private theorem ok_root_10_6_2 : run_root_10_6 T5_2 suffix3863 = some suffix3863 := by decide +kernel

private theorem ok_root_10_6_3 : run_root_10_6 T5_3 suffix3863 = some suffix3863 := by decide +kernel

private theorem ok_root_10_6_4 : run_root_10_6 T5_4 suffix3863 = some suffix3863 := by decide +kernel

private theorem ok_root_10_6_5 : run_root_10_6 T5_5 suffix3863 = some suffix3863 := by decide +kernel

private theorem ok_root_10_6_6 : run_root_10_6 T5_6 suffix3863 = some suffix3929 := by decide +kernel

private theorem ok_root_10_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.l T4_6.l T5_7.l suffix3930 = some suffix3967 := by decide +kernel

private theorem ok_root_10_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.l T4_6.l T5_7.r suffix3967 = some suffix3969 := by decide +kernel

private theorem ok_root_10_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.l T4_6.r T5_7.l suffix3969 = some suffix3969 := by decide +kernel

private theorem ok_root_10_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.l T4_6.r T5_7.r suffix3969 = some suffix3969 := by decide +kernel

private theorem ok_root_10_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.r T4_6.l T5_7.l suffix3969 = some suffix4029 := by decide +kernel

private theorem ok_root_10_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.r T4_6.l T5_7.r suffix4029 = some suffix4032 := by decide +kernel

private theorem ok_root_10_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.r T4_6.r T5_7.l suffix4032 = some suffix4033 := by decide +kernel

private theorem ok_root_10_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.r T4_6.r T5_7.r suffix4033 = some suffix4033 := by decide +kernel

private theorem ok_root_10_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.l T4_6.l T5_7.l suffix4033 = some suffix4160 := by decide +kernel

private theorem ok_root_10_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.l T4_6.l T5_7.r suffix4160 = some suffix4213 := by decide +kernel

private theorem ok_root_10_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.l T4_6.r T5_7.l suffix4213 = some suffix4214 := by decide +kernel

private theorem ok_root_10_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.l T4_6.r T5_7.r suffix4214 = some suffix4215 := by decide +kernel

private theorem ok_root_10_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.r T4_6.l T5_7.l suffix4215 = some suffix4456 := by decide +kernel

private theorem ok_root_10_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.r T4_6.l T5_7.r suffix4456 = some suffix4564 := by decide +kernel

private theorem ok_root_10_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.r T4_6.r T5_7.l suffix4564 = some suffix4565 := by decide +kernel

private theorem ok_root_10_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.r T4_6.r T5_7.r suffix4565 = some suffix4568 := by decide +kernel

private theorem ok_root_10_6_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.l T4_6.l T5_7.l suffix4568 = some suffix4568 := by decide +kernel

private theorem ok_root_10_6_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.l T4_6.l T5_7.r suffix4568 = some suffix4568 := by decide +kernel

private theorem ok_root_10_6_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.l T4_6.r T5_7.l suffix4568 = some suffix4568 := by decide +kernel

private theorem ok_root_10_6_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.l T4_6.r T5_7.r suffix4568 = some suffix4568 := by decide +kernel

private theorem ok_root_10_6_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.r T4_6.l T5_7.l suffix4568 = some suffix4569 := by decide +kernel

private theorem ok_root_10_6_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.r T4_6.l T5_7.r suffix4569 = some suffix4569 := by decide +kernel

private theorem ok_root_10_6_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.r T4_6.r T5_7.l suffix4569 = some suffix4569 := by decide +kernel

private theorem ok_root_10_6_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.r T4_6.r T5_7.r suffix4569 = some suffix4569 := by decide +kernel

private theorem ok_root_10_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.l T4_6.l T5_7.l suffix4569 = some suffix4571 := by decide +kernel

private theorem ok_root_10_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.l T4_6.l T5_7.r suffix4571 = some suffix4572 := by decide +kernel

private theorem ok_root_10_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.l T4_6.r T5_7.l suffix4572 = some suffix4572 := by decide +kernel

private theorem ok_root_10_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.l T4_6.r T5_7.r suffix4572 = some suffix4572 := by decide +kernel

private theorem ok_root_10_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.r T4_6.l T5_7.l suffix4572 = some suffix4580 := by decide +kernel

private theorem ok_root_10_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.r T4_6.l T5_7.r suffix4580 = some suffix4588 := by decide +kernel

private theorem ok_root_10_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.r T4_6.r T5_7.l suffix4588 = some suffix4588 := by decide +kernel

private theorem ok_root_10_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.r T4_6.r T5_7.r suffix4588 = some suffix4589 := by decide +kernel

private theorem ok_root_10_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_10.v).add T4_6.v).add T5_7.v) T1_9 T2_11 T3_10 T4_6 T5_7 suffix3929 = some suffix4589 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_11 T3_10 T4_6 T5_7 suffix3930 = some suffix4589
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3967)
            · exact ok_root_10_6_7_b0
            · exact ok_root_10_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
            · exact ok_root_10_6_7_b2
            · exact ok_root_10_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4029)
            · exact ok_root_10_6_7_b4
            · exact ok_root_10_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
            · exact ok_root_10_6_7_b6
            · exact ok_root_10_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4215)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4160)
            · exact ok_root_10_6_7_b8
            · exact ok_root_10_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4214)
            · exact ok_root_10_6_7_b10
            · exact ok_root_10_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4456)
            · exact ok_root_10_6_7_b12
            · exact ok_root_10_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4565)
            · exact ok_root_10_6_7_b14
            · exact ok_root_10_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
            · exact ok_root_10_6_7_b16
            · exact ok_root_10_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
            · exact ok_root_10_6_7_b18
            · exact ok_root_10_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
            · exact ok_root_10_6_7_b20
            · exact ok_root_10_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
            · exact ok_root_10_6_7_b22
            · exact ok_root_10_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4572)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4571)
            · exact ok_root_10_6_7_b24
            · exact ok_root_10_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4572)
            · exact ok_root_10_6_7_b26
            · exact ok_root_10_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
            · exact ok_root_10_6_7_b28
            · exact ok_root_10_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4588)
            · exact ok_root_10_6_7_b30
            · exact ok_root_10_6_7_b31

private theorem ok_root_10_6_8 : run_root_10_6 T5_8 suffix4589 = some suffix4593 := by decide +kernel

private theorem ok_root_10_6_9 : run_root_10_6 T5_9 suffix4593 = some suffix4593 := by decide +kernel

private theorem ok_root_10_6_10 : run_root_10_6 T5_10 suffix4593 = some suffix4593 := by decide +kernel

private theorem ok_root_10_6_11 : run_root_10_6 T5_11 suffix4593 = some suffix4593 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix3863 = some suffix4593 := by
  have h12 : allH [] run_root_10_6 suffix4593 = some suffix4593 := rfl
  have h11 := prepend (f := run_root_10_6) ok_root_10_6_11 h12
  have h10 := prepend (f := run_root_10_6) ok_root_10_6_10 h11
  have h9 := prepend (f := run_root_10_6) ok_root_10_6_9 h10
  have h8 := prepend (f := run_root_10_6) ok_root_10_6_8 h9
  have h7 := prepend (f := run_root_10_6) ok_root_10_6_7 h8
  have h6 := prepend (f := run_root_10_6) ok_root_10_6_6 h7
  have h5 := prepend (f := run_root_10_6) ok_root_10_6_5 h6
  have h4 := prepend (f := run_root_10_6) ok_root_10_6_4 h5
  have h3 := prepend (f := run_root_10_6) ok_root_10_6_3 h4
  have h2 := prepend (f := run_root_10_6) ok_root_10_6_2 h3
  have h1 := prepend (f := run_root_10_6) ok_root_10_6_1 h2
  have h0 := prepend (f := run_root_10_6) ok_root_10_6_0 h1
  exact h0

private theorem ok_root_10_7 : run_root_10 T4_7 suffix4593 = some suffix4594 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix4594 = some suffix4594 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix4594 = some suffix4594 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix4594 = some suffix4594 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix4594 = some suffix4595 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix710 = some suffix4595 := by
  have h12 : allH [] run_root_10 suffix4595 = some suffix4595 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

private theorem ok_root_11 : run_root T3_11 suffix4595 = some suffix4644 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_11.v) T1_9 T2_11 L3 L4 L5 suffix0 = some suffix4644 := by
  have h12 : allH [] run_root suffix4644 = some suffix4644 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

/-- Every original top-level bin accepts its portion of the source hint stream. -/
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_11

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_9_11 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_11 L3 L4 L5 hs_9_11 = true := by
  rw [Replay09_11.original]
  exact Replay09_11.checked
#print axioms sub2_9_11
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_9_11 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
