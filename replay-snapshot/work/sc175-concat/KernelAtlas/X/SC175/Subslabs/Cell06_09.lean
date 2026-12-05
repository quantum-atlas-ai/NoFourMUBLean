import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell06_09
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_9.v).add v.v) T1_6 T2_9 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix19 = some suffix76 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix76 = some suffix89 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix89 = some suffix92 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix92 = some suffix95 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix95 = some suffix101 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix101 = some suffix159 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_9.v).add T3_7.v).add v.v) T1_6 T2_9 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix159 = some suffix161 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix161 = some suffix184 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix184 = some suffix196 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix196 = some suffix197 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix197 = some suffix198 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix198 = some suffix200 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix200 = some suffix204 := by decide +kernel

private noncomputable def run_root_7_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_7.v).add T4_7.v).add v.v) T1_6 T2_9 T3_7 T4_7 v

private theorem ok_root_7_7_0 : run_root_7_7 T5_0 suffix204 = some suffix317 := by decide +kernel

private theorem ok_root_7_7_1 : run_root_7_7 T5_1 suffix317 = some suffix512 := by decide +kernel

private theorem ok_root_7_7_2 : run_root_7_7 T5_2 suffix512 = some suffix513 := by decide +kernel

private theorem ok_root_7_7_3 : run_root_7_7 T5_3 suffix513 = some suffix514 := by decide +kernel

private theorem ok_root_7_7_4 : run_root_7_7 T5_4 suffix514 = some suffix514 := by decide +kernel

private theorem ok_root_7_7_5 : run_root_7_7 T5_5 suffix514 = some suffix514 := by decide +kernel

private theorem ok_root_7_7_6 : run_root_7_7 T5_6 suffix514 = some suffix514 := by decide +kernel

private theorem ok_root_7_7_7 : run_root_7_7 T5_7 suffix514 = some suffix514 := by decide +kernel

private theorem ok_root_7_7_8 : run_root_7_7 T5_8 suffix514 = some suffix514 := by decide +kernel

private theorem ok_root_7_7_9 : run_root_7_7 T5_9 suffix514 = some suffix514 := by decide +kernel

private theorem ok_root_7_7_10 : run_root_7_7 T5_10 suffix514 = some suffix514 := by decide +kernel

private theorem ok_root_7_7_11 : run_root_7_7 T5_11 suffix514 = some suffix516 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix204 = some suffix516 := by
  have h12 : allH [] run_root_7_7 suffix516 = some suffix516 := rfl
  have h11 := prepend (f := run_root_7_7) ok_root_7_7_11 h12
  have h10 := prepend (f := run_root_7_7) ok_root_7_7_10 h11
  have h9 := prepend (f := run_root_7_7) ok_root_7_7_9 h10
  have h8 := prepend (f := run_root_7_7) ok_root_7_7_8 h9
  have h7 := prepend (f := run_root_7_7) ok_root_7_7_7 h8
  have h6 := prepend (f := run_root_7_7) ok_root_7_7_6 h7
  have h5 := prepend (f := run_root_7_7) ok_root_7_7_5 h6
  have h4 := prepend (f := run_root_7_7) ok_root_7_7_4 h5
  have h3 := prepend (f := run_root_7_7) ok_root_7_7_3 h4
  have h2 := prepend (f := run_root_7_7) ok_root_7_7_2 h3
  have h1 := prepend (f := run_root_7_7) ok_root_7_7_1 h2
  have h0 := prepend (f := run_root_7_7) ok_root_7_7_0 h1
  exact h0

private noncomputable def run_root_7_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_7.v).add T4_8.v).add v.v) T1_6 T2_9 T3_7 T4_8 v

private theorem ok_root_7_8_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_9.l T3_7.l T4_8.l T5_0.l suffix517 = some suffix518 := by decide +kernel

private theorem ok_root_7_8_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_9.l T3_7.l T4_8.l T5_0.r suffix518 = some suffix521 := by decide +kernel

private theorem ok_root_7_8_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_9.l T3_7.l T4_8.r T5_0.l suffix521 = some suffix521 := by decide +kernel

private theorem ok_root_7_8_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_9.l T3_7.l T4_8.r T5_0.r suffix521 = some suffix521 := by decide +kernel

private theorem ok_root_7_8_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_9.l T3_7.r T4_8.l T5_0.l suffix521 = some suffix521 := by decide +kernel

private theorem ok_root_7_8_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_9.l T3_7.r T4_8.l T5_0.r suffix521 = some suffix522 := by decide +kernel

private theorem ok_root_7_8_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_9.l T3_7.r T4_8.r T5_0.l suffix522 = some suffix522 := by decide +kernel

private theorem ok_root_7_8_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_9.l T3_7.r T4_8.r T5_0.r suffix522 = some suffix522 := by decide +kernel

private theorem ok_root_7_8_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_9.r T3_7.l T4_8.l T5_0.l suffix522 = some suffix530 := by decide +kernel

private theorem ok_root_7_8_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_9.r T3_7.l T4_8.l T5_0.r suffix530 = some suffix627 := by decide +kernel

private theorem ok_root_7_8_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_9.r T3_7.l T4_8.r T5_0.l suffix627 = some suffix627 := by decide +kernel

private theorem ok_root_7_8_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_9.r T3_7.l T4_8.r T5_0.r suffix627 = some suffix630 := by decide +kernel

private theorem ok_root_7_8_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_9.r T3_7.r T4_8.l T5_0.l suffix630 = some suffix631 := by decide +kernel

private theorem ok_root_7_8_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_9.r T3_7.r T4_8.l T5_0.r suffix631 = some suffix684 := by decide +kernel

private theorem ok_root_7_8_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_9.r T3_7.r T4_8.r T5_0.l suffix684 = some suffix684 := by decide +kernel

private theorem ok_root_7_8_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_9.r T3_7.r T4_8.r T5_0.r suffix684 = some suffix686 := by decide +kernel

private theorem ok_root_7_8_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_9.l T3_7.l T4_8.l T5_0.l suffix686 = some suffix686 := by decide +kernel

private theorem ok_root_7_8_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_9.l T3_7.l T4_8.l T5_0.r suffix686 = some suffix690 := by decide +kernel

private theorem ok_root_7_8_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_9.l T3_7.l T4_8.r T5_0.l suffix690 = some suffix690 := by decide +kernel

private theorem ok_root_7_8_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_9.l T3_7.l T4_8.r T5_0.r suffix690 = some suffix691 := by decide +kernel

private theorem ok_root_7_8_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_9.l T3_7.r T4_8.l T5_0.l suffix691 = some suffix691 := by decide +kernel

private theorem ok_root_7_8_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_9.l T3_7.r T4_8.l T5_0.r suffix691 = some suffix692 := by decide +kernel

private theorem ok_root_7_8_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_9.l T3_7.r T4_8.r T5_0.l suffix692 = some suffix692 := by decide +kernel

private theorem ok_root_7_8_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_9.l T3_7.r T4_8.r T5_0.r suffix692 = some suffix692 := by decide +kernel

private theorem ok_root_7_8_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_9.r T3_7.l T4_8.l T5_0.l suffix692 = some suffix693 := by decide +kernel

private theorem ok_root_7_8_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_9.r T3_7.l T4_8.l T5_0.r suffix693 = some suffix909 := by decide +kernel

private theorem ok_root_7_8_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_9.r T3_7.l T4_8.r T5_0.l suffix909 = some suffix910 := by decide +kernel

private theorem ok_root_7_8_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_9.r T3_7.l T4_8.r T5_0.r suffix910 = some suffix952 := by decide +kernel

private theorem ok_root_7_8_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_9.r T3_7.r T4_8.l T5_0.l suffix952 = some suffix953 := by decide +kernel

private theorem ok_root_7_8_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_9.r T3_7.r T4_8.l T5_0.r suffix953 = some suffix1087 := by decide +kernel

private theorem ok_root_7_8_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_9.r T3_7.r T4_8.r T5_0.l suffix1087 = some suffix1087 := by decide +kernel

private theorem ok_root_7_8_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_9.r T3_7.r T4_8.r T5_0.r suffix1087 = some suffix1124 := by decide +kernel

private theorem ok_root_7_8_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_7.v).add T4_8.v).add T5_0.v) T1_6 T2_9 T3_7 T4_8 T5_0 suffix516 = some suffix1124 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_7 T4_8 T5_0 suffix517 = some suffix1124
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix686)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix518)
            · exact ok_root_7_8_0_b0
            · exact ok_root_7_8_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
            · exact ok_root_7_8_0_b2
            · exact ok_root_7_8_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
            · exact ok_root_7_8_0_b4
            · exact ok_root_7_8_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
            · exact ok_root_7_8_0_b6
            · exact ok_root_7_8_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
            · exact ok_root_7_8_0_b8
            · exact ok_root_7_8_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_7_8_0_b10
            · exact ok_root_7_8_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
            · exact ok_root_7_8_0_b12
            · exact ok_root_7_8_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix684)
            · exact ok_root_7_8_0_b14
            · exact ok_root_7_8_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix686)
            · exact ok_root_7_8_0_b16
            · exact ok_root_7_8_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix690)
            · exact ok_root_7_8_0_b18
            · exact ok_root_7_8_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
            · exact ok_root_7_8_0_b20
            · exact ok_root_7_8_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
            · exact ok_root_7_8_0_b22
            · exact ok_root_7_8_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_7_8_0_b24
            · exact ok_root_7_8_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
            · exact ok_root_7_8_0_b26
            · exact ok_root_7_8_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix953)
            · exact ok_root_7_8_0_b28
            · exact ok_root_7_8_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
            · exact ok_root_7_8_0_b30
            · exact ok_root_7_8_0_b31

private theorem ok_root_7_8_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_9.l T3_7.l T4_8.l T5_1.l suffix1125 = some suffix1129 := by decide +kernel

private theorem ok_root_7_8_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_9.l T3_7.l T4_8.l T5_1.r suffix1129 = some suffix1130 := by decide +kernel

private theorem ok_root_7_8_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_9.l T3_7.l T4_8.r T5_1.l suffix1130 = some suffix1130 := by decide +kernel

private theorem ok_root_7_8_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_9.l T3_7.l T4_8.r T5_1.r suffix1130 = some suffix1130 := by decide +kernel

private theorem ok_root_7_8_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_9.l T3_7.r T4_8.l T5_1.l suffix1130 = some suffix1132 := by decide +kernel

private theorem ok_root_7_8_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_9.l T3_7.r T4_8.l T5_1.r suffix1132 = some suffix1133 := by decide +kernel

private theorem ok_root_7_8_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_9.l T3_7.r T4_8.r T5_1.l suffix1133 = some suffix1133 := by decide +kernel

private theorem ok_root_7_8_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_9.l T3_7.r T4_8.r T5_1.r suffix1133 = some suffix1133 := by decide +kernel

private theorem ok_root_7_8_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_9.r T3_7.l T4_8.l T5_1.l suffix1133 = some suffix1266 := by decide +kernel

private theorem ok_root_7_8_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_9.r T3_7.l T4_8.l T5_1.r suffix1266 = some suffix1270 := by decide +kernel

private theorem ok_root_7_8_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_9.r T3_7.l T4_8.r T5_1.l suffix1270 = some suffix1274 := by decide +kernel

private theorem ok_root_7_8_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_9.r T3_7.l T4_8.r T5_1.r suffix1274 = some suffix1274 := by decide +kernel

private theorem ok_root_7_8_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_9.r T3_7.r T4_8.l T5_1.l suffix1274 = some suffix1393 := by decide +kernel

private theorem ok_root_7_8_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_9.r T3_7.r T4_8.l T5_1.r suffix1393 = some suffix1399 := by decide +kernel

private theorem ok_root_7_8_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_9.r T3_7.r T4_8.r T5_1.l suffix1399 = some suffix1402 := by decide +kernel

private theorem ok_root_7_8_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_9.r T3_7.r T4_8.r T5_1.r suffix1402 = some suffix1403 := by decide +kernel

private theorem ok_root_7_8_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_9.l T3_7.l T4_8.l T5_1.l suffix1403 = some suffix1420 := by decide +kernel

private theorem ok_root_7_8_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_9.l T3_7.l T4_8.l T5_1.r suffix1420 = some suffix1421 := by decide +kernel

private theorem ok_root_7_8_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_9.l T3_7.l T4_8.r T5_1.l suffix1421 = some suffix1422 := by decide +kernel

private theorem ok_root_7_8_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_9.l T3_7.l T4_8.r T5_1.r suffix1422 = some suffix1423 := by decide +kernel

private theorem ok_root_7_8_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_9.l T3_7.r T4_8.l T5_1.l suffix1423 = some suffix1428 := by decide +kernel

private theorem ok_root_7_8_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_9.l T3_7.r T4_8.l T5_1.r suffix1428 = some suffix1429 := by decide +kernel

private theorem ok_root_7_8_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_9.l T3_7.r T4_8.r T5_1.l suffix1429 = some suffix1430 := by decide +kernel

private theorem ok_root_7_8_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_9.l T3_7.r T4_8.r T5_1.r suffix1430 = some suffix1431 := by decide +kernel

private theorem ok_root_7_8_1_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.l T3_7.l.l T4_8.l.l T5_1.l.l suffix1432 = some suffix1433 := by decide +kernel

private theorem ok_root_7_8_1_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.l T3_7.l.l T4_8.l.l T5_1.l.r suffix1433 = some suffix1434 := by decide +kernel

private theorem ok_root_7_8_1_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.l T3_7.l.l T4_8.l.r T5_1.l.l suffix1434 = some suffix1435 := by decide +kernel

private theorem ok_root_7_8_1_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.l T3_7.l.l T4_8.l.r T5_1.l.r suffix1435 = some suffix1436 := by decide +kernel

private theorem ok_root_7_8_1_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.l T3_7.l.r T4_8.l.l T5_1.l.l suffix1436 = some suffix1469 := by decide +kernel

private theorem ok_root_7_8_1_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.l T3_7.l.r T4_8.l.l T5_1.l.r suffix1469 = some suffix1498 := by decide +kernel

private theorem ok_root_7_8_1_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.l T3_7.l.r T4_8.l.r T5_1.l.l suffix1498 = some suffix1525 := by decide +kernel

private theorem ok_root_7_8_1_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.l T3_7.l.r T4_8.l.r T5_1.l.r suffix1525 = some suffix1547 := by decide +kernel

private theorem ok_root_7_8_1_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.r T3_7.l.l T4_8.l.l T5_1.l.l suffix1547 = some suffix1548 := by decide +kernel

private theorem ok_root_7_8_1_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.r T3_7.l.l T4_8.l.l T5_1.l.r suffix1548 = some suffix1549 := by decide +kernel

private theorem ok_root_7_8_1_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.r T3_7.l.l T4_8.l.r T5_1.l.l suffix1549 = some suffix1550 := by decide +kernel

private theorem ok_root_7_8_1_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.r T3_7.l.l T4_8.l.r T5_1.l.r suffix1550 = some suffix1551 := by decide +kernel

private theorem ok_root_7_8_1_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.r T3_7.l.r T4_8.l.l T5_1.l.l suffix1551 = some suffix1584 := by decide +kernel

private theorem ok_root_7_8_1_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.r T3_7.l.r T4_8.l.l T5_1.l.r suffix1584 = some suffix1617 := by decide +kernel

private theorem ok_root_7_8_1_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.r T3_7.l.r T4_8.l.r T5_1.l.l suffix1617 = some suffix1650 := by decide +kernel

private theorem ok_root_7_8_1_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.r T3_7.l.r T4_8.l.r T5_1.l.r suffix1650 = some suffix1683 := by decide +kernel

private theorem ok_root_7_8_1_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.l T3_7.l.l T4_8.l.l T5_1.l.l suffix1683 = some suffix1684 := by decide +kernel

private theorem ok_root_7_8_1_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.l T3_7.l.l T4_8.l.l T5_1.l.r suffix1684 = some suffix1685 := by decide +kernel

private theorem ok_root_7_8_1_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.l T3_7.l.l T4_8.l.r T5_1.l.l suffix1685 = some suffix1686 := by decide +kernel

private theorem ok_root_7_8_1_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.l T3_7.l.l T4_8.l.r T5_1.l.r suffix1686 = some suffix1687 := by decide +kernel

private theorem ok_root_7_8_1_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.l T3_7.l.r T4_8.l.l T5_1.l.l suffix1687 = some suffix1714 := by decide +kernel

private theorem ok_root_7_8_1_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.l T3_7.l.r T4_8.l.l T5_1.l.r suffix1714 = some suffix1737 := by decide +kernel

private theorem ok_root_7_8_1_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.l T3_7.l.r T4_8.l.r T5_1.l.l suffix1737 = some suffix1767 := by decide +kernel

private theorem ok_root_7_8_1_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.l T3_7.l.r T4_8.l.r T5_1.l.r suffix1767 = some suffix1800 := by decide +kernel

private theorem ok_root_7_8_1_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.r T3_7.l.l T4_8.l.l T5_1.l.l suffix1800 = some suffix1801 := by decide +kernel

private theorem ok_root_7_8_1_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.r T3_7.l.l T4_8.l.l T5_1.l.r suffix1801 = some suffix1802 := by decide +kernel

private theorem ok_root_7_8_1_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.r T3_7.l.l T4_8.l.r T5_1.l.l suffix1802 = some suffix1803 := by decide +kernel

private theorem ok_root_7_8_1_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.r T3_7.l.l T4_8.l.r T5_1.l.r suffix1803 = some suffix1804 := by decide +kernel

private theorem ok_root_7_8_1_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.r T3_7.l.r T4_8.l.l T5_1.l.l suffix1804 = some suffix1837 := by decide +kernel

private theorem ok_root_7_8_1_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.r T3_7.l.r T4_8.l.l T5_1.l.r suffix1837 = some suffix1869 := by decide +kernel

private theorem ok_root_7_8_1_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.r T3_7.l.r T4_8.l.r T5_1.l.l suffix1869 = some suffix1902 := by decide +kernel

private theorem ok_root_7_8_1_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.r T3_7.l.r T4_8.l.r T5_1.l.r suffix1902 = some suffix1935 := by decide +kernel

private theorem ok_root_7_8_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_9.r T3_7.l T4_8.l T5_1.l suffix1431 = some suffix1935 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_7.l T4_8.l T5_1.l suffix1432 = some suffix1935
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1683)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1547)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1433)
            · exact ok_root_7_8_1_b24_b0
            · exact ok_root_7_8_1_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1435)
            · exact ok_root_7_8_1_b24_b2
            · exact ok_root_7_8_1_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1469)
            · exact ok_root_7_8_1_b24_b4
            · exact ok_root_7_8_1_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1525)
            · exact ok_root_7_8_1_b24_b6
            · exact ok_root_7_8_1_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1548)
            · exact ok_root_7_8_1_b24_b8
            · exact ok_root_7_8_1_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1550)
            · exact ok_root_7_8_1_b24_b10
            · exact ok_root_7_8_1_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1584)
            · exact ok_root_7_8_1_b24_b12
            · exact ok_root_7_8_1_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1650)
            · exact ok_root_7_8_1_b24_b14
            · exact ok_root_7_8_1_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1687)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
            · exact ok_root_7_8_1_b24_b16
            · exact ok_root_7_8_1_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
            · exact ok_root_7_8_1_b24_b18
            · exact ok_root_7_8_1_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
            · exact ok_root_7_8_1_b24_b20
            · exact ok_root_7_8_1_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1767)
            · exact ok_root_7_8_1_b24_b22
            · exact ok_root_7_8_1_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
            · exact ok_root_7_8_1_b24_b24
            · exact ok_root_7_8_1_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1803)
            · exact ok_root_7_8_1_b24_b26
            · exact ok_root_7_8_1_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
            · exact ok_root_7_8_1_b24_b28
            · exact ok_root_7_8_1_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
            · exact ok_root_7_8_1_b24_b30
            · exact ok_root_7_8_1_b24_b31

private theorem ok_root_7_8_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_9.r T3_7.l T4_8.l T5_1.r suffix1935 = some suffix2031 := by decide +kernel

private theorem ok_root_7_8_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_9.r T3_7.l T4_8.r T5_1.l suffix2031 = some suffix2215 := by decide +kernel

private theorem ok_root_7_8_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_9.r T3_7.l T4_8.r T5_1.r suffix2215 = some suffix2249 := by decide +kernel

private theorem ok_root_7_8_1_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.l T3_7.r.l T4_8.l.l T5_1.l.l suffix2250 = some suffix2275 := by decide +kernel

private theorem ok_root_7_8_1_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.l T3_7.r.l T4_8.l.l T5_1.l.r suffix2275 = some suffix2296 := by decide +kernel

private theorem ok_root_7_8_1_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.l T3_7.r.l T4_8.l.r T5_1.l.l suffix2296 = some suffix2311 := by decide +kernel

private theorem ok_root_7_8_1_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.l T3_7.r.l T4_8.l.r T5_1.l.r suffix2311 = some suffix2327 := by decide +kernel

private theorem ok_root_7_8_1_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.l T3_7.r.r T4_8.l.l T5_1.l.l suffix2327 = some suffix2328 := by decide +kernel

private theorem ok_root_7_8_1_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.l T3_7.r.r T4_8.l.l T5_1.l.r suffix2328 = some suffix2329 := by decide +kernel

private theorem ok_root_7_8_1_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.l T3_7.r.r T4_8.l.r T5_1.l.l suffix2329 = some suffix2330 := by decide +kernel

private theorem ok_root_7_8_1_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.l T3_7.r.r T4_8.l.r T5_1.l.r suffix2330 = some suffix2331 := by decide +kernel

private theorem ok_root_7_8_1_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.r T3_7.r.l T4_8.l.l T5_1.l.l suffix2331 = some suffix2364 := by decide +kernel

private theorem ok_root_7_8_1_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.r T3_7.r.l T4_8.l.l T5_1.l.r suffix2364 = some suffix2397 := by decide +kernel

private theorem ok_root_7_8_1_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.r T3_7.r.l T4_8.l.r T5_1.l.l suffix2397 = some suffix2430 := by decide +kernel

private theorem ok_root_7_8_1_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.r T3_7.r.l T4_8.l.r T5_1.l.r suffix2430 = some suffix2463 := by decide +kernel

private theorem ok_root_7_8_1_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.r T3_7.r.r T4_8.l.l T5_1.l.l suffix2463 = some suffix2484 := by decide +kernel

private theorem ok_root_7_8_1_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.r T3_7.r.r T4_8.l.l T5_1.l.r suffix2484 = some suffix2505 := by decide +kernel

private theorem ok_root_7_8_1_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_9.r.r T3_7.r.r T4_8.l.r T5_1.l.l suffix2505 = some suffix2529 := by decide +kernel

private theorem ok_root_7_8_1_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_9.r.r T3_7.r.r T4_8.l.r T5_1.l.r suffix2529 = some suffix2555 := by decide +kernel

private theorem ok_root_7_8_1_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.l T3_7.r.l T4_8.l.l T5_1.l.l suffix2555 = some suffix2569 := by decide +kernel

private theorem ok_root_7_8_1_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.l T3_7.r.l T4_8.l.l T5_1.l.r suffix2569 = some suffix2586 := by decide +kernel

private theorem ok_root_7_8_1_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.l T3_7.r.l T4_8.l.r T5_1.l.l suffix2586 = some suffix2607 := by decide +kernel

private theorem ok_root_7_8_1_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.l T3_7.r.l T4_8.l.r T5_1.l.r suffix2607 = some suffix2631 := by decide +kernel

private theorem ok_root_7_8_1_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.l T3_7.r.r T4_8.l.l T5_1.l.l suffix2631 = some suffix2632 := by decide +kernel

private theorem ok_root_7_8_1_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.l T3_7.r.r T4_8.l.l T5_1.l.r suffix2632 = some suffix2633 := by decide +kernel

private theorem ok_root_7_8_1_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.l T3_7.r.r T4_8.l.r T5_1.l.l suffix2633 = some suffix2634 := by decide +kernel

private theorem ok_root_7_8_1_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.l T3_7.r.r T4_8.l.r T5_1.l.r suffix2634 = some suffix2635 := by decide +kernel

private theorem ok_root_7_8_1_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.r T3_7.r.l T4_8.l.l T5_1.l.l suffix2635 = some suffix2666 := by decide +kernel

private theorem ok_root_7_8_1_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.r T3_7.r.l T4_8.l.l T5_1.l.r suffix2666 = some suffix2699 := by decide +kernel

private theorem ok_root_7_8_1_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.r T3_7.r.l T4_8.l.r T5_1.l.l suffix2699 = some suffix2732 := by decide +kernel

private theorem ok_root_7_8_1_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.r T3_7.r.l T4_8.l.r T5_1.l.r suffix2732 = some suffix2765 := by decide +kernel

private theorem ok_root_7_8_1_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.r T3_7.r.r T4_8.l.l T5_1.l.l suffix2765 = some suffix2766 := by decide +kernel

private theorem ok_root_7_8_1_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.r T3_7.r.r T4_8.l.l T5_1.l.r suffix2766 = some suffix2767 := by decide +kernel

private theorem ok_root_7_8_1_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.r T3_7.r.r T4_8.l.r T5_1.l.l suffix2767 = some suffix2793 := by decide +kernel

private theorem ok_root_7_8_1_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.r T3_7.r.r T4_8.l.r T5_1.l.r suffix2793 = some suffix2826 := by decide +kernel

private theorem ok_root_7_8_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_9.r T3_7.r T4_8.l T5_1.l suffix2249 = some suffix2826 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_7.r T4_8.l T5_1.l suffix2250 = some suffix2826
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2555)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2275)
            · exact ok_root_7_8_1_b28_b0
            · exact ok_root_7_8_1_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2311)
            · exact ok_root_7_8_1_b28_b2
            · exact ok_root_7_8_1_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_7_8_1_b28_b4
            · exact ok_root_7_8_1_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
            · exact ok_root_7_8_1_b28_b6
            · exact ok_root_7_8_1_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
            · exact ok_root_7_8_1_b28_b8
            · exact ok_root_7_8_1_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2430)
            · exact ok_root_7_8_1_b28_b10
            · exact ok_root_7_8_1_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2484)
            · exact ok_root_7_8_1_b28_b12
            · exact ok_root_7_8_1_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2529)
            · exact ok_root_7_8_1_b28_b14
            · exact ok_root_7_8_1_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2635)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2569)
            · exact ok_root_7_8_1_b28_b16
            · exact ok_root_7_8_1_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
            · exact ok_root_7_8_1_b28_b18
            · exact ok_root_7_8_1_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
            · exact ok_root_7_8_1_b28_b20
            · exact ok_root_7_8_1_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_7_8_1_b28_b22
            · exact ok_root_7_8_1_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
            · exact ok_root_7_8_1_b28_b24
            · exact ok_root_7_8_1_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2732)
            · exact ok_root_7_8_1_b28_b26
            · exact ok_root_7_8_1_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2766)
            · exact ok_root_7_8_1_b28_b28
            · exact ok_root_7_8_1_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
            · exact ok_root_7_8_1_b28_b30
            · exact ok_root_7_8_1_b28_b31

private theorem ok_root_7_8_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_9.r T3_7.r T4_8.l T5_1.r suffix2826 = some suffix2953 := by decide +kernel

private theorem ok_root_7_8_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_9.r T3_7.r T4_8.r T5_1.l suffix2953 = some suffix3166 := by decide +kernel

private theorem ok_root_7_8_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_9.r T3_7.r T4_8.r T5_1.r suffix3166 = some suffix3234 := by decide +kernel

private theorem ok_root_7_8_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_7.v).add T4_8.v).add T5_1.v) T1_6 T2_9 T3_7 T4_8 T5_1 suffix1124 = some suffix3234 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_7 T4_8 T5_1 suffix1125 = some suffix3234
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1403)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
            · exact ok_root_7_8_1_b0
            · exact ok_root_7_8_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
            · exact ok_root_7_8_1_b2
            · exact ok_root_7_8_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
            · exact ok_root_7_8_1_b4
            · exact ok_root_7_8_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
            · exact ok_root_7_8_1_b6
            · exact ok_root_7_8_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1274)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1266)
            · exact ok_root_7_8_1_b8
            · exact ok_root_7_8_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1274)
            · exact ok_root_7_8_1_b10
            · exact ok_root_7_8_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_7_8_1_b12
            · exact ok_root_7_8_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1402)
            · exact ok_root_7_8_1_b14
            · exact ok_root_7_8_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1420)
            · exact ok_root_7_8_1_b16
            · exact ok_root_7_8_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
            · exact ok_root_7_8_1_b18
            · exact ok_root_7_8_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
            · exact ok_root_7_8_1_b20
            · exact ok_root_7_8_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
            · exact ok_root_7_8_1_b22
            · exact ok_root_7_8_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
            · exact ok_root_7_8_1_b24
            · exact ok_root_7_8_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2215)
            · exact ok_root_7_8_1_b26
            · exact ok_root_7_8_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2826)
            · exact ok_root_7_8_1_b28
            · exact ok_root_7_8_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3166)
            · exact ok_root_7_8_1_b30
            · exact ok_root_7_8_1_b31

private theorem ok_root_7_8_2 : run_root_7_8 T5_2 suffix3234 = some suffix3240 := by decide +kernel

private theorem ok_root_7_8_3 : run_root_7_8 T5_3 suffix3240 = some suffix3240 := by decide +kernel

private theorem ok_root_7_8_4 : run_root_7_8 T5_4 suffix3240 = some suffix3240 := by decide +kernel

private theorem ok_root_7_8_5 : run_root_7_8 T5_5 suffix3240 = some suffix3240 := by decide +kernel

private theorem ok_root_7_8_6 : run_root_7_8 T5_6 suffix3240 = some suffix3240 := by decide +kernel

private theorem ok_root_7_8_7 : run_root_7_8 T5_7 suffix3240 = some suffix3240 := by decide +kernel

private theorem ok_root_7_8_8 : run_root_7_8 T5_8 suffix3240 = some suffix3240 := by decide +kernel

private theorem ok_root_7_8_9 : run_root_7_8 T5_9 suffix3240 = some suffix3240 := by decide +kernel

private theorem ok_root_7_8_10 : run_root_7_8 T5_10 suffix3240 = some suffix3240 := by decide +kernel

private theorem ok_root_7_8_11 : run_root_7_8 T5_11 suffix3240 = some suffix3241 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix516 = some suffix3241 := by
  have h12 : allH [] run_root_7_8 suffix3241 = some suffix3241 := rfl
  have h11 := prepend (f := run_root_7_8) ok_root_7_8_11 h12
  have h10 := prepend (f := run_root_7_8) ok_root_7_8_10 h11
  have h9 := prepend (f := run_root_7_8) ok_root_7_8_9 h10
  have h8 := prepend (f := run_root_7_8) ok_root_7_8_8 h9
  have h7 := prepend (f := run_root_7_8) ok_root_7_8_7 h8
  have h6 := prepend (f := run_root_7_8) ok_root_7_8_6 h7
  have h5 := prepend (f := run_root_7_8) ok_root_7_8_5 h6
  have h4 := prepend (f := run_root_7_8) ok_root_7_8_4 h5
  have h3 := prepend (f := run_root_7_8) ok_root_7_8_3 h4
  have h2 := prepend (f := run_root_7_8) ok_root_7_8_2 h3
  have h1 := prepend (f := run_root_7_8) ok_root_7_8_1 h2
  have h0 := prepend (f := run_root_7_8) ok_root_7_8_0 h1
  exact h0

private theorem ok_root_7_9 : run_root_7 T4_9 suffix3241 = some suffix3245 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix3245 = some suffix3245 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix3245 = some suffix3245 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix159 = some suffix3245 := by
  have h12 : allH [] run_root_7 suffix3245 = some suffix3245 := rfl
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

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add v.v) T1_6 T2_9 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix3245 = some suffix3247 := by decide +kernel

private noncomputable def run_root_8_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add T4_1.v).add v.v) T1_6 T2_9 T3_8 T4_1 v

private theorem ok_root_8_1_0 : run_root_8_1 T5_0 suffix3247 = some suffix3249 := by decide +kernel

private theorem ok_root_8_1_1 : run_root_8_1 T5_1 suffix3249 = some suffix3249 := by decide +kernel

private theorem ok_root_8_1_2 : run_root_8_1 T5_2 suffix3249 = some suffix3249 := by decide +kernel

private theorem ok_root_8_1_3 : run_root_8_1 T5_3 suffix3249 = some suffix3249 := by decide +kernel

private theorem ok_root_8_1_4 : run_root_8_1 T5_4 suffix3249 = some suffix3249 := by decide +kernel

private theorem ok_root_8_1_5 : run_root_8_1 T5_5 suffix3249 = some suffix3249 := by decide +kernel

private theorem ok_root_8_1_6 : run_root_8_1 T5_6 suffix3249 = some suffix3249 := by decide +kernel

private theorem ok_root_8_1_7 : run_root_8_1 T5_7 suffix3249 = some suffix3249 := by decide +kernel

private theorem ok_root_8_1_8 : run_root_8_1 T5_8 suffix3249 = some suffix3249 := by decide +kernel

private theorem ok_root_8_1_9 : run_root_8_1 T5_9 suffix3249 = some suffix3250 := by decide +kernel

private theorem ok_root_8_1_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.l T4_1.l T5_10.l suffix3251 = some suffix3254 := by decide +kernel

private theorem ok_root_8_1_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.l T4_1.l T5_10.r suffix3254 = some suffix3271 := by decide +kernel

private theorem ok_root_8_1_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.l T4_1.r T5_10.l suffix3271 = some suffix3288 := by decide +kernel

private theorem ok_root_8_1_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.l T4_1.r T5_10.r suffix3288 = some suffix3532 := by decide +kernel

private theorem ok_root_8_1_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.r T4_1.l T5_10.l suffix3532 = some suffix3533 := by decide +kernel

private theorem ok_root_8_1_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.r T4_1.l T5_10.r suffix3533 = some suffix3534 := by decide +kernel

private theorem ok_root_8_1_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.r T4_1.r T5_10.l suffix3534 = some suffix3541 := by decide +kernel

private theorem ok_root_8_1_10_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.l T5_10.r.l suffix3542 = some suffix3543 := by decide +kernel

private theorem ok_root_8_1_10_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.l T5_10.r.r suffix3543 = some suffix3556 := by decide +kernel

private theorem ok_root_8_1_10_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.r T5_10.r.l suffix3556 = some suffix3576 := by decide +kernel

private theorem ok_root_8_1_10_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.r T5_10.r.r suffix3576 = some suffix3605 := by decide +kernel

private theorem ok_root_8_1_10_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.l T5_10.r.l suffix3605 = some suffix3606 := by decide +kernel

private theorem ok_root_8_1_10_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.l T5_10.r.r suffix3606 = some suffix3607 := by decide +kernel

private theorem ok_root_8_1_10_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.r T5_10.r.l suffix3607 = some suffix3608 := by decide +kernel

private theorem ok_root_8_1_10_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.r T5_10.r.r suffix3608 = some suffix3615 := by decide +kernel

private theorem ok_root_8_1_10_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.l T5_10.r.l suffix3615 = some suffix3616 := by decide +kernel

private theorem ok_root_8_1_10_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.l T5_10.r.r suffix3616 = some suffix3645 := by decide +kernel

private theorem ok_root_8_1_10_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.r T5_10.r.l suffix3645 = some suffix3667 := by decide +kernel

private theorem ok_root_8_1_10_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.r T5_10.r.r suffix3667 = some suffix3700 := by decide +kernel

private theorem ok_root_8_1_10_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.l T5_10.r.l suffix3700 = some suffix3701 := by decide +kernel

private theorem ok_root_8_1_10_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.l T5_10.r.r suffix3701 = some suffix3708 := by decide +kernel

private theorem ok_root_8_1_10_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.r T5_10.r.l suffix3708 = some suffix3709 := by decide +kernel

private theorem ok_root_8_1_10_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.r T5_10.r.r suffix3709 = some suffix3734 := by decide +kernel

private theorem ok_root_8_1_10_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.l T5_10.r.l suffix3734 = some suffix3735 := by decide +kernel

private theorem ok_root_8_1_10_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.l T5_10.r.r suffix3735 = some suffix3749 := by decide +kernel

private theorem ok_root_8_1_10_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.r T5_10.r.l suffix3749 = some suffix3780 := by decide +kernel

private theorem ok_root_8_1_10_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.r T5_10.r.r suffix3780 = some suffix3813 := by decide +kernel

private theorem ok_root_8_1_10_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.l T5_10.r.l suffix3813 = some suffix3814 := by decide +kernel

private theorem ok_root_8_1_10_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.l T5_10.r.r suffix3814 = some suffix3815 := by decide +kernel

private theorem ok_root_8_1_10_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.r T5_10.r.l suffix3815 = some suffix3823 := by decide +kernel

private theorem ok_root_8_1_10_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.r T5_10.r.r suffix3823 = some suffix3847 := by decide +kernel

private theorem ok_root_8_1_10_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.l T5_10.r.l suffix3847 = some suffix3848 := by decide +kernel

private theorem ok_root_8_1_10_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.l T5_10.r.r suffix3848 = some suffix3878 := by decide +kernel

private theorem ok_root_8_1_10_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.r T5_10.r.l suffix3878 = some suffix3911 := by decide +kernel

private theorem ok_root_8_1_10_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.r T5_10.r.r suffix3911 = some suffix3944 := by decide +kernel

private theorem ok_root_8_1_10_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.l T5_10.r.l suffix3944 = some suffix3945 := by decide +kernel

private theorem ok_root_8_1_10_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.l T5_10.r.r suffix3945 = some suffix3958 := by decide +kernel

private theorem ok_root_8_1_10_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.r T5_10.r.l suffix3958 = some suffix3972 := by decide +kernel

private theorem ok_root_8_1_10_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.r T5_10.r.r suffix3972 = some suffix4005 := by decide +kernel

private theorem ok_root_8_1_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.r T4_1.r T5_10.r suffix3541 = some suffix4005 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_9.l T3_8.r T4_1.r T5_10.r suffix3542 = some suffix4005
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3734)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3615)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3543)
            · exact ok_root_8_1_10_b7_b0
            · exact ok_root_8_1_10_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
            · exact ok_root_8_1_10_b7_b2
            · exact ok_root_8_1_10_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3606)
            · exact ok_root_8_1_10_b7_b4
            · exact ok_root_8_1_10_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
            · exact ok_root_8_1_10_b7_b6
            · exact ok_root_8_1_10_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3616)
            · exact ok_root_8_1_10_b7_b8
            · exact ok_root_8_1_10_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
            · exact ok_root_8_1_10_b7_b10
            · exact ok_root_8_1_10_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
            · exact ok_root_8_1_10_b7_b12
            · exact ok_root_8_1_10_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3709)
            · exact ok_root_8_1_10_b7_b14
            · exact ok_root_8_1_10_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3847)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3735)
            · exact ok_root_8_1_10_b7_b16
            · exact ok_root_8_1_10_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3780)
            · exact ok_root_8_1_10_b7_b18
            · exact ok_root_8_1_10_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
            · exact ok_root_8_1_10_b7_b20
            · exact ok_root_8_1_10_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3823)
            · exact ok_root_8_1_10_b7_b22
            · exact ok_root_8_1_10_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3944)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3848)
            · exact ok_root_8_1_10_b7_b24
            · exact ok_root_8_1_10_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3911)
            · exact ok_root_8_1_10_b7_b26
            · exact ok_root_8_1_10_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
            · exact ok_root_8_1_10_b7_b28
            · exact ok_root_8_1_10_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3972)
            · exact ok_root_8_1_10_b7_b30
            · exact ok_root_8_1_10_b7_b31

private theorem ok_root_8_1_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.l T4_1.l T5_10.l suffix4005 = some suffix4005 := by decide +kernel

private theorem ok_root_8_1_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.l T4_1.l T5_10.r suffix4005 = some suffix4006 := by decide +kernel

private theorem ok_root_8_1_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.l T4_1.r T5_10.l suffix4006 = some suffix4007 := by decide +kernel

private theorem ok_root_8_1_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.l T4_1.r T5_10.r suffix4007 = some suffix4092 := by decide +kernel

private theorem ok_root_8_1_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.r T4_1.l T5_10.l suffix4092 = some suffix4092 := by decide +kernel

private theorem ok_root_8_1_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.r T4_1.l T5_10.r suffix4092 = some suffix4093 := by decide +kernel

private theorem ok_root_8_1_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.r T4_1.r T5_10.l suffix4093 = some suffix4094 := by decide +kernel

private theorem ok_root_8_1_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.r T4_1.r T5_10.r suffix4094 = some suffix4222 := by decide +kernel

private theorem ok_root_8_1_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.l T4_1.l T5_10.l suffix4222 = some suffix4223 := by decide +kernel

private theorem ok_root_8_1_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.l T4_1.l T5_10.r suffix4223 = some suffix4224 := by decide +kernel

private theorem ok_root_8_1_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.l T4_1.r T5_10.l suffix4224 = some suffix4229 := by decide +kernel

private theorem ok_root_8_1_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.l T4_1.r T5_10.r suffix4229 = some suffix4326 := by decide +kernel

private theorem ok_root_8_1_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.r T4_1.l T5_10.l suffix4326 = some suffix4326 := by decide +kernel

private theorem ok_root_8_1_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.r T4_1.l T5_10.r suffix4326 = some suffix4327 := by decide +kernel

private theorem ok_root_8_1_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.r T4_1.r T5_10.l suffix4327 = some suffix4328 := by decide +kernel

private theorem ok_root_8_1_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.r T4_1.r T5_10.r suffix4328 = some suffix4481 := by decide +kernel

private theorem ok_root_8_1_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.l T4_1.l T5_10.l suffix4481 = some suffix4481 := by decide +kernel

private theorem ok_root_8_1_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.l T4_1.l T5_10.r suffix4481 = some suffix4482 := by decide +kernel

private theorem ok_root_8_1_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.l T4_1.r T5_10.l suffix4482 = some suffix4483 := by decide +kernel

private theorem ok_root_8_1_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.l T4_1.r T5_10.r suffix4483 = some suffix4519 := by decide +kernel

private theorem ok_root_8_1_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.r T4_1.l T5_10.l suffix4519 = some suffix4519 := by decide +kernel

private theorem ok_root_8_1_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.r T4_1.l T5_10.r suffix4519 = some suffix4520 := by decide +kernel

private theorem ok_root_8_1_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.r T4_1.r T5_10.l suffix4520 = some suffix4521 := by decide +kernel

private theorem ok_root_8_1_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.r T4_1.r T5_10.r suffix4521 = some suffix4602 := by decide +kernel

private theorem ok_root_8_1_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add T4_1.v).add T5_10.v) T1_6 T2_9 T3_8 T4_1 T5_10 suffix3250 = some suffix4602 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_8 T4_1 T5_10 suffix3251 = some suffix4602
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4222)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4005)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3254)
            · exact ok_root_8_1_10_b0
            · exact ok_root_8_1_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
            · exact ok_root_8_1_10_b2
            · exact ok_root_8_1_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3533)
            · exact ok_root_8_1_10_b4
            · exact ok_root_8_1_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3541)
            · exact ok_root_8_1_10_b6
            · exact ok_root_8_1_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4092)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4005)
            · exact ok_root_8_1_10_b8
            · exact ok_root_8_1_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
            · exact ok_root_8_1_10_b10
            · exact ok_root_8_1_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4092)
            · exact ok_root_8_1_10_b12
            · exact ok_root_8_1_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4094)
            · exact ok_root_8_1_10_b14
            · exact ok_root_8_1_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4481)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4223)
            · exact ok_root_8_1_10_b16
            · exact ok_root_8_1_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4229)
            · exact ok_root_8_1_10_b18
            · exact ok_root_8_1_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
            · exact ok_root_8_1_10_b20
            · exact ok_root_8_1_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4328)
            · exact ok_root_8_1_10_b22
            · exact ok_root_8_1_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4519)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4481)
            · exact ok_root_8_1_10_b24
            · exact ok_root_8_1_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4483)
            · exact ok_root_8_1_10_b26
            · exact ok_root_8_1_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4519)
            · exact ok_root_8_1_10_b28
            · exact ok_root_8_1_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4521)
            · exact ok_root_8_1_10_b30
            · exact ok_root_8_1_10_b31

private theorem ok_root_8_1_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.l T4_1.l T5_11.l suffix4603 = some suffix4604 := by decide +kernel

private theorem ok_root_8_1_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.l T4_1.l T5_11.r suffix4604 = some suffix4604 := by decide +kernel

private theorem ok_root_8_1_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.l T4_1.r T5_11.l suffix4604 = some suffix4691 := by decide +kernel

private theorem ok_root_8_1_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.l T4_1.r T5_11.r suffix4691 = some suffix4692 := by decide +kernel

private theorem ok_root_8_1_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.r T4_1.l T5_11.l suffix4692 = some suffix4695 := by decide +kernel

private theorem ok_root_8_1_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.r T4_1.l T5_11.r suffix4695 = some suffix4695 := by decide +kernel

private theorem ok_root_8_1_11_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.l T5_11.l.l suffix4696 = some suffix4697 := by decide +kernel

private theorem ok_root_8_1_11_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.l T5_11.l.r suffix4697 = some suffix4697 := by decide +kernel

private theorem ok_root_8_1_11_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.r T5_11.l.l suffix4697 = some suffix4712 := by decide +kernel

private theorem ok_root_8_1_11_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.r T5_11.l.r suffix4712 = some suffix4713 := by decide +kernel

private theorem ok_root_8_1_11_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.l T5_11.l.l suffix4713 = some suffix4714 := by decide +kernel

private theorem ok_root_8_1_11_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.l T5_11.l.r suffix4714 = some suffix4714 := by decide +kernel

private theorem ok_root_8_1_11_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.r T5_11.l.l suffix4714 = some suffix4715 := by decide +kernel

private theorem ok_root_8_1_11_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.r T5_11.l.r suffix4715 = some suffix4716 := by decide +kernel

private theorem ok_root_8_1_11_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.l T5_11.l.l suffix4716 = some suffix4733 := by decide +kernel

private theorem ok_root_8_1_11_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.l T5_11.l.r suffix4733 = some suffix4734 := by decide +kernel

private theorem ok_root_8_1_11_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.r T5_11.l.l suffix4734 = some suffix4767 := by decide +kernel

private theorem ok_root_8_1_11_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.r T5_11.l.r suffix4767 = some suffix4768 := by decide +kernel

private theorem ok_root_8_1_11_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.l T5_11.l.l suffix4768 = some suffix4774 := by decide +kernel

private theorem ok_root_8_1_11_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.l T5_11.l.r suffix4774 = some suffix4775 := by decide +kernel

private theorem ok_root_8_1_11_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.r T5_11.l.l suffix4775 = some suffix4802 := by decide +kernel

private theorem ok_root_8_1_11_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.r T5_11.l.r suffix4802 = some suffix4803 := by decide +kernel

private theorem ok_root_8_1_11_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.l T5_11.l.l suffix4803 = some suffix4804 := by decide +kernel

private theorem ok_root_8_1_11_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.l T5_11.l.r suffix4804 = some suffix4804 := by decide +kernel

private theorem ok_root_8_1_11_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.r T5_11.l.l suffix4804 = some suffix4829 := by decide +kernel

private theorem ok_root_8_1_11_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.r T5_11.l.r suffix4829 = some suffix4830 := by decide +kernel

private theorem ok_root_8_1_11_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.l T5_11.l.l suffix4830 = some suffix4831 := by decide +kernel

private theorem ok_root_8_1_11_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.l T5_11.l.r suffix4831 = some suffix4831 := by decide +kernel

private theorem ok_root_8_1_11_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.r T5_11.l.l suffix4831 = some suffix4847 := by decide +kernel

private theorem ok_root_8_1_11_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.r T5_11.l.r suffix4847 = some suffix4848 := by decide +kernel

private theorem ok_root_8_1_11_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.l T5_11.l.l suffix4848 = some suffix4873 := by decide +kernel

private theorem ok_root_8_1_11_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.l T5_11.l.r suffix4873 = some suffix4874 := by decide +kernel

private theorem ok_root_8_1_11_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.r T5_11.l.l suffix4874 = some suffix4907 := by decide +kernel

private theorem ok_root_8_1_11_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.r T5_11.l.r suffix4907 = some suffix4934 := by decide +kernel

private theorem ok_root_8_1_11_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.l T5_11.l.l suffix4934 = some suffix4948 := by decide +kernel

private theorem ok_root_8_1_11_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.l T5_11.l.r suffix4948 = some suffix4949 := by decide +kernel

private theorem ok_root_8_1_11_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.r T5_11.l.l suffix4949 = some suffix4982 := by decide +kernel

private theorem ok_root_8_1_11_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.r T5_11.l.r suffix4982 = some suffix5002 := by decide +kernel

private theorem ok_root_8_1_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.r T4_1.r T5_11.l suffix4695 = some suffix5002 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_9.l T3_8.r T4_1.r T5_11.l suffix4696 = some suffix5002
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4803)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4716)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4697)
            · exact ok_root_8_1_11_b6_b0
            · exact ok_root_8_1_11_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4712)
            · exact ok_root_8_1_11_b6_b2
            · exact ok_root_8_1_11_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4714)
            · exact ok_root_8_1_11_b6_b4
            · exact ok_root_8_1_11_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4715)
            · exact ok_root_8_1_11_b6_b6
            · exact ok_root_8_1_11_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4768)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4733)
            · exact ok_root_8_1_11_b6_b8
            · exact ok_root_8_1_11_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
            · exact ok_root_8_1_11_b6_b10
            · exact ok_root_8_1_11_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4774)
            · exact ok_root_8_1_11_b6_b12
            · exact ok_root_8_1_11_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4802)
            · exact ok_root_8_1_11_b6_b14
            · exact ok_root_8_1_11_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4830)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4804)
            · exact ok_root_8_1_11_b6_b16
            · exact ok_root_8_1_11_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
            · exact ok_root_8_1_11_b6_b18
            · exact ok_root_8_1_11_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4831)
            · exact ok_root_8_1_11_b6_b20
            · exact ok_root_8_1_11_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
            · exact ok_root_8_1_11_b6_b22
            · exact ok_root_8_1_11_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4873)
            · exact ok_root_8_1_11_b6_b24
            · exact ok_root_8_1_11_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4907)
            · exact ok_root_8_1_11_b6_b26
            · exact ok_root_8_1_11_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
            · exact ok_root_8_1_11_b6_b28
            · exact ok_root_8_1_11_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4982)
            · exact ok_root_8_1_11_b6_b30
            · exact ok_root_8_1_11_b6_b31

private theorem ok_root_8_1_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.r T4_1.r T5_11.r suffix5002 = some suffix5007 := by decide +kernel

private theorem ok_root_8_1_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.l T4_1.l T5_11.l suffix5007 = some suffix5008 := by decide +kernel

private theorem ok_root_8_1_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.l T4_1.l T5_11.r suffix5008 = some suffix5008 := by decide +kernel

private theorem ok_root_8_1_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.l T4_1.r T5_11.l suffix5008 = some suffix5103 := by decide +kernel

private theorem ok_root_8_1_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.l T4_1.r T5_11.r suffix5103 = some suffix5104 := by decide +kernel

private theorem ok_root_8_1_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.r T4_1.l T5_11.l suffix5104 = some suffix5105 := by decide +kernel

private theorem ok_root_8_1_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.r T4_1.l T5_11.r suffix5105 = some suffix5106 := by decide +kernel

private theorem ok_root_8_1_11_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.l suffix5107 = some suffix5108 := by decide +kernel

private theorem ok_root_8_1_11_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.r suffix5108 = some suffix5109 := by decide +kernel

private theorem ok_root_8_1_11_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.l suffix5109 = some suffix5142 := by decide +kernel

private theorem ok_root_8_1_11_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.r suffix5142 = some suffix5175 := by decide +kernel

private theorem ok_root_8_1_11_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.l suffix5175 = some suffix5176 := by decide +kernel

private theorem ok_root_8_1_11_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.r suffix5176 = some suffix5177 := by decide +kernel

private theorem ok_root_8_1_11_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.l suffix5177 = some suffix5208 := by decide +kernel

private theorem ok_root_8_1_11_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.r suffix5208 = some suffix5237 := by decide +kernel

private theorem ok_root_8_1_11_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.l suffix5237 = some suffix5238 := by decide +kernel

private theorem ok_root_8_1_11_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.r suffix5238 = some suffix5239 := by decide +kernel

private theorem ok_root_8_1_11_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.l suffix5239 = some suffix5240 := by decide +kernel

private theorem ok_root_8_1_11_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.r suffix5240 = some suffix5241 := by decide +kernel

private theorem ok_root_8_1_11_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.l suffix5241 = some suffix5242 := by decide +kernel

private theorem ok_root_8_1_11_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.r suffix5242 = some suffix5243 := by decide +kernel

private theorem ok_root_8_1_11_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.l suffix5243 = some suffix5244 := by decide +kernel

private theorem ok_root_8_1_11_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.r suffix5244 = some suffix5245 := by decide +kernel

private theorem ok_root_8_1_11_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.l suffix5245 = some suffix5246 := by decide +kernel

private theorem ok_root_8_1_11_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.r suffix5246 = some suffix5247 := by decide +kernel

private theorem ok_root_8_1_11_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.l suffix5247 = some suffix5280 := by decide +kernel

private theorem ok_root_8_1_11_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.r suffix5280 = some suffix5313 := by decide +kernel

private theorem ok_root_8_1_11_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.l suffix5313 = some suffix5314 := by decide +kernel

private theorem ok_root_8_1_11_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.r suffix5314 = some suffix5315 := by decide +kernel

private theorem ok_root_8_1_11_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.l suffix5315 = some suffix5348 := by decide +kernel

private theorem ok_root_8_1_11_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.r suffix5348 = some suffix5381 := by decide +kernel

private theorem ok_root_8_1_11_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.l suffix5381 = some suffix5382 := by decide +kernel

private theorem ok_root_8_1_11_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.r suffix5382 = some suffix5383 := by decide +kernel

private theorem ok_root_8_1_11_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.l suffix5383 = some suffix5416 := by decide +kernel

private theorem ok_root_8_1_11_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.r suffix5416 = some suffix5449 := by decide +kernel

private theorem ok_root_8_1_11_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.l suffix5449 = some suffix5450 := by decide +kernel

private theorem ok_root_8_1_11_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.r suffix5450 = some suffix5451 := by decide +kernel

private theorem ok_root_8_1_11_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.l suffix5451 = some suffix5482 := by decide +kernel

private theorem ok_root_8_1_11_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.r suffix5482 = some suffix5515 := by decide +kernel

private theorem ok_root_8_1_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.r T4_1.r T5_11.l suffix5106 = some suffix5515 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_9.r T3_8.r T4_1.r T5_11.l suffix5107 = some suffix5515
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5245)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5237)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5175)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
            · exact ok_root_8_1_11_b14_b0
            · exact ok_root_8_1_11_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5142)
            · exact ok_root_8_1_11_b14_b2
            · exact ok_root_8_1_11_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5176)
            · exact ok_root_8_1_11_b14_b4
            · exact ok_root_8_1_11_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5208)
            · exact ok_root_8_1_11_b14_b6
            · exact ok_root_8_1_11_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5241)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5238)
            · exact ok_root_8_1_11_b14_b8
            · exact ok_root_8_1_11_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5240)
            · exact ok_root_8_1_11_b14_b10
            · exact ok_root_8_1_11_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5242)
            · exact ok_root_8_1_11_b14_b12
            · exact ok_root_8_1_11_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
            · exact ok_root_8_1_11_b14_b14
            · exact ok_root_8_1_11_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5381)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
            · exact ok_root_8_1_11_b14_b16
            · exact ok_root_8_1_11_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
            · exact ok_root_8_1_11_b14_b18
            · exact ok_root_8_1_11_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
            · exact ok_root_8_1_11_b14_b20
            · exact ok_root_8_1_11_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
            · exact ok_root_8_1_11_b14_b22
            · exact ok_root_8_1_11_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5449)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5382)
            · exact ok_root_8_1_11_b14_b24
            · exact ok_root_8_1_11_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5416)
            · exact ok_root_8_1_11_b14_b26
            · exact ok_root_8_1_11_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5450)
            · exact ok_root_8_1_11_b14_b28
            · exact ok_root_8_1_11_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5482)
            · exact ok_root_8_1_11_b14_b30
            · exact ok_root_8_1_11_b14_b31

private theorem ok_root_8_1_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.r T4_1.r T5_11.r suffix5515 = some suffix5536 := by decide +kernel

private theorem ok_root_8_1_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.l T4_1.l T5_11.l suffix5536 = some suffix5536 := by decide +kernel

private theorem ok_root_8_1_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.l T4_1.l T5_11.r suffix5536 = some suffix5536 := by decide +kernel

private theorem ok_root_8_1_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.l T4_1.r T5_11.l suffix5536 = some suffix5570 := by decide +kernel

private theorem ok_root_8_1_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.l T4_1.r T5_11.r suffix5570 = some suffix5570 := by decide +kernel

private theorem ok_root_8_1_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.r T4_1.l T5_11.l suffix5570 = some suffix5570 := by decide +kernel

private theorem ok_root_8_1_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.r T4_1.l T5_11.r suffix5570 = some suffix5570 := by decide +kernel

private theorem ok_root_8_1_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.r T4_1.r T5_11.l suffix5570 = some suffix5696 := by decide +kernel

private theorem ok_root_8_1_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.r T4_1.r T5_11.r suffix5696 = some suffix5697 := by decide +kernel

private theorem ok_root_8_1_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.l T4_1.l T5_11.l suffix5697 = some suffix5698 := by decide +kernel

private theorem ok_root_8_1_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.l T4_1.l T5_11.r suffix5698 = some suffix5698 := by decide +kernel

private theorem ok_root_8_1_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.l T4_1.r T5_11.l suffix5698 = some suffix5769 := by decide +kernel

private theorem ok_root_8_1_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.l T4_1.r T5_11.r suffix5769 = some suffix5770 := by decide +kernel

private theorem ok_root_8_1_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.r T4_1.l T5_11.l suffix5770 = some suffix5771 := by decide +kernel

private theorem ok_root_8_1_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.r T4_1.l T5_11.r suffix5771 = some suffix5771 := by decide +kernel

private theorem ok_root_8_1_11_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.l suffix5772 = some suffix5773 := by decide +kernel

private theorem ok_root_8_1_11_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.r suffix5773 = some suffix5774 := by decide +kernel

private theorem ok_root_8_1_11_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.l suffix5774 = some suffix5807 := by decide +kernel

private theorem ok_root_8_1_11_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.r suffix5807 = some suffix5838 := by decide +kernel

private theorem ok_root_8_1_11_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.l suffix5838 = some suffix5839 := by decide +kernel

private theorem ok_root_8_1_11_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.r suffix5839 = some suffix5840 := by decide +kernel

private theorem ok_root_8_1_11_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.l suffix5840 = some suffix5873 := by decide +kernel

private theorem ok_root_8_1_11_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.r suffix5873 = some suffix5906 := by decide +kernel

private theorem ok_root_8_1_11_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.l suffix5906 = some suffix5907 := by decide +kernel

private theorem ok_root_8_1_11_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.r suffix5907 = some suffix5908 := by decide +kernel

private theorem ok_root_8_1_11_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.l suffix5908 = some suffix5939 := by decide +kernel

private theorem ok_root_8_1_11_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.r suffix5939 = some suffix5964 := by decide +kernel

private theorem ok_root_8_1_11_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.l suffix5964 = some suffix5965 := by decide +kernel

private theorem ok_root_8_1_11_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.r suffix5965 = some suffix5966 := by decide +kernel

private theorem ok_root_8_1_11_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.l suffix5966 = some suffix5999 := by decide +kernel

private theorem ok_root_8_1_11_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.r suffix5999 = some suffix6032 := by decide +kernel

private theorem ok_root_8_1_11_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.l suffix6032 = some suffix6033 := by decide +kernel

private theorem ok_root_8_1_11_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.r suffix6033 = some suffix6033 := by decide +kernel

private theorem ok_root_8_1_11_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.l suffix6033 = some suffix6034 := by decide +kernel

private theorem ok_root_8_1_11_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.r suffix6034 = some suffix6035 := by decide +kernel

private theorem ok_root_8_1_11_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.l suffix6035 = some suffix6036 := by decide +kernel

private theorem ok_root_8_1_11_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.r suffix6036 = some suffix6036 := by decide +kernel

private theorem ok_root_8_1_11_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.l suffix6036 = some suffix6037 := by decide +kernel

private theorem ok_root_8_1_11_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.r suffix6037 = some suffix6038 := by decide +kernel

private theorem ok_root_8_1_11_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.l suffix6038 = some suffix6038 := by decide +kernel

private theorem ok_root_8_1_11_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.r suffix6038 = some suffix6038 := by decide +kernel

private theorem ok_root_8_1_11_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.l suffix6038 = some suffix6039 := by decide +kernel

private theorem ok_root_8_1_11_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.r suffix6039 = some suffix6040 := by decide +kernel

private theorem ok_root_8_1_11_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.l suffix6040 = some suffix6040 := by decide +kernel

private theorem ok_root_8_1_11_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.r suffix6040 = some suffix6040 := by decide +kernel

private theorem ok_root_8_1_11_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.l suffix6040 = some suffix6041 := by decide +kernel

private theorem ok_root_8_1_11_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.r suffix6041 = some suffix6042 := by decide +kernel

private theorem ok_root_8_1_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.r T4_1.r T5_11.l suffix5771 = some suffix6042 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_8.r T4_1.r T5_11.l suffix5772 = some suffix6042
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6032)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5906)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5773)
            · exact ok_root_8_1_11_b30_b0
            · exact ok_root_8_1_11_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5807)
            · exact ok_root_8_1_11_b30_b2
            · exact ok_root_8_1_11_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5839)
            · exact ok_root_8_1_11_b30_b4
            · exact ok_root_8_1_11_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5873)
            · exact ok_root_8_1_11_b30_b6
            · exact ok_root_8_1_11_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5907)
            · exact ok_root_8_1_11_b30_b8
            · exact ok_root_8_1_11_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5939)
            · exact ok_root_8_1_11_b30_b10
            · exact ok_root_8_1_11_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5965)
            · exact ok_root_8_1_11_b30_b12
            · exact ok_root_8_1_11_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5999)
            · exact ok_root_8_1_11_b30_b14
            · exact ok_root_8_1_11_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6038)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6035)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6033)
            · exact ok_root_8_1_11_b30_b16
            · exact ok_root_8_1_11_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6034)
            · exact ok_root_8_1_11_b30_b18
            · exact ok_root_8_1_11_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6036)
            · exact ok_root_8_1_11_b30_b20
            · exact ok_root_8_1_11_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6037)
            · exact ok_root_8_1_11_b30_b22
            · exact ok_root_8_1_11_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6040)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6038)
            · exact ok_root_8_1_11_b30_b24
            · exact ok_root_8_1_11_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6039)
            · exact ok_root_8_1_11_b30_b26
            · exact ok_root_8_1_11_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6040)
            · exact ok_root_8_1_11_b30_b28
            · exact ok_root_8_1_11_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6041)
            · exact ok_root_8_1_11_b30_b30
            · exact ok_root_8_1_11_b30_b31

private theorem ok_root_8_1_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.r T4_1.r T5_11.r suffix6042 = some suffix6054 := by decide +kernel

private theorem ok_root_8_1_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add T4_1.v).add T5_11.v) T1_6 T2_9 T3_8 T4_1 T5_11 suffix4602 = some suffix6054 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_8 T4_1 T5_11 suffix4603 = some suffix6054
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5536)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5007)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4604)
            · exact ok_root_8_1_11_b0
            · exact ok_root_8_1_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4691)
            · exact ok_root_8_1_11_b2
            · exact ok_root_8_1_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4695)
            · exact ok_root_8_1_11_b4
            · exact ok_root_8_1_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5002)
            · exact ok_root_8_1_11_b6
            · exact ok_root_8_1_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5008)
            · exact ok_root_8_1_11_b8
            · exact ok_root_8_1_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5103)
            · exact ok_root_8_1_11_b10
            · exact ok_root_8_1_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5105)
            · exact ok_root_8_1_11_b12
            · exact ok_root_8_1_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5515)
            · exact ok_root_8_1_11_b14
            · exact ok_root_8_1_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5697)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5536)
            · exact ok_root_8_1_11_b16
            · exact ok_root_8_1_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_8_1_11_b18
            · exact ok_root_8_1_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_8_1_11_b20
            · exact ok_root_8_1_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5696)
            · exact ok_root_8_1_11_b22
            · exact ok_root_8_1_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5770)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5698)
            · exact ok_root_8_1_11_b24
            · exact ok_root_8_1_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5769)
            · exact ok_root_8_1_11_b26
            · exact ok_root_8_1_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5771)
            · exact ok_root_8_1_11_b28
            · exact ok_root_8_1_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6042)
            · exact ok_root_8_1_11_b30
            · exact ok_root_8_1_11_b31

private theorem ok_root_8_1 : run_root_8 T4_1 suffix3247 = some suffix6054 := by
  have h12 : allH [] run_root_8_1 suffix6054 = some suffix6054 := rfl
  have h11 := prepend (f := run_root_8_1) ok_root_8_1_11 h12
  have h10 := prepend (f := run_root_8_1) ok_root_8_1_10 h11
  have h9 := prepend (f := run_root_8_1) ok_root_8_1_9 h10
  have h8 := prepend (f := run_root_8_1) ok_root_8_1_8 h9
  have h7 := prepend (f := run_root_8_1) ok_root_8_1_7 h8
  have h6 := prepend (f := run_root_8_1) ok_root_8_1_6 h7
  have h5 := prepend (f := run_root_8_1) ok_root_8_1_5 h6
  have h4 := prepend (f := run_root_8_1) ok_root_8_1_4 h5
  have h3 := prepend (f := run_root_8_1) ok_root_8_1_3 h4
  have h2 := prepend (f := run_root_8_1) ok_root_8_1_2 h3
  have h1 := prepend (f := run_root_8_1) ok_root_8_1_1 h2
  have h0 := prepend (f := run_root_8_1) ok_root_8_1_0 h1
  exact h0

private noncomputable def run_root_8_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add T4_2.v).add v.v) T1_6 T2_9 T3_8 T4_2 v

private theorem ok_root_8_2_0 : run_root_8_2 T5_0 suffix6054 = some suffix6058 := by decide +kernel

private theorem ok_root_8_2_1 : run_root_8_2 T5_1 suffix6058 = some suffix6058 := by decide +kernel

private theorem ok_root_8_2_2 : run_root_8_2 T5_2 suffix6058 = some suffix6058 := by decide +kernel

private theorem ok_root_8_2_3 : run_root_8_2 T5_3 suffix6058 = some suffix6058 := by decide +kernel

private theorem ok_root_8_2_4 : run_root_8_2 T5_4 suffix6058 = some suffix6058 := by decide +kernel

private theorem ok_root_8_2_5 : run_root_8_2 T5_5 suffix6058 = some suffix6058 := by decide +kernel

private theorem ok_root_8_2_6 : run_root_8_2 T5_6 suffix6058 = some suffix6058 := by decide +kernel

private theorem ok_root_8_2_7 : run_root_8_2 T5_7 suffix6058 = some suffix6058 := by decide +kernel

private theorem ok_root_8_2_8 : run_root_8_2 T5_8 suffix6058 = some suffix6058 := by decide +kernel

private theorem ok_root_8_2_9 : run_root_8_2 T5_9 suffix6058 = some suffix6059 := by decide +kernel

private theorem ok_root_8_2_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.l T4_2.l T5_10.l suffix6060 = some suffix6069 := by decide +kernel

private theorem ok_root_8_2_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.l T4_2.l T5_10.r suffix6069 = some suffix6192 := by decide +kernel

private theorem ok_root_8_2_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.l T4_2.r T5_10.l suffix6192 = some suffix6193 := by decide +kernel

private theorem ok_root_8_2_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.l T4_2.r T5_10.r suffix6193 = some suffix6194 := by decide +kernel

private theorem ok_root_8_2_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.r T4_2.l T5_10.l suffix6194 = some suffix6199 := by decide +kernel

private theorem ok_root_8_2_10_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.l suffix6200 = some suffix6201 := by decide +kernel

private theorem ok_root_8_2_10_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.r suffix6201 = some suffix6223 := by decide +kernel

private theorem ok_root_8_2_10_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.l suffix6223 = some suffix6224 := by decide +kernel

private theorem ok_root_8_2_10_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.r suffix6224 = some suffix6225 := by decide +kernel

private theorem ok_root_8_2_10_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.l suffix6225 = some suffix6226 := by decide +kernel

private theorem ok_root_8_2_10_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.r suffix6226 = some suffix6232 := by decide +kernel

private theorem ok_root_8_2_10_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.l suffix6232 = some suffix6232 := by decide +kernel

private theorem ok_root_8_2_10_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.r suffix6232 = some suffix6233 := by decide +kernel

private theorem ok_root_8_2_10_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.l suffix6233 = some suffix6234 := by decide +kernel

private theorem ok_root_8_2_10_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.r suffix6234 = some suffix6267 := by decide +kernel

private theorem ok_root_8_2_10_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.l suffix6267 = some suffix6268 := by decide +kernel

private theorem ok_root_8_2_10_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.r suffix6268 = some suffix6269 := by decide +kernel

private theorem ok_root_8_2_10_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.l suffix6269 = some suffix6270 := by decide +kernel

private theorem ok_root_8_2_10_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.r suffix6270 = some suffix6292 := by decide +kernel

private theorem ok_root_8_2_10_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.l suffix6292 = some suffix6292 := by decide +kernel

private theorem ok_root_8_2_10_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.r suffix6292 = some suffix6293 := by decide +kernel

private theorem ok_root_8_2_10_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.l suffix6293 = some suffix6325 := by decide +kernel

private theorem ok_root_8_2_10_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.r suffix6325 = some suffix6358 := by decide +kernel

private theorem ok_root_8_2_10_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.l suffix6358 = some suffix6359 := by decide +kernel

private theorem ok_root_8_2_10_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.r suffix6359 = some suffix6360 := by decide +kernel

private theorem ok_root_8_2_10_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.l suffix6360 = some suffix6371 := by decide +kernel

private theorem ok_root_8_2_10_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.r suffix6371 = some suffix6400 := by decide +kernel

private theorem ok_root_8_2_10_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.l suffix6400 = some suffix6401 := by decide +kernel

private theorem ok_root_8_2_10_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.r suffix6401 = some suffix6417 := by decide +kernel

private theorem ok_root_8_2_10_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.l suffix6417 = some suffix6449 := by decide +kernel

private theorem ok_root_8_2_10_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.r suffix6449 = some suffix6482 := by decide +kernel

private theorem ok_root_8_2_10_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.l suffix6482 = some suffix6483 := by decide +kernel

private theorem ok_root_8_2_10_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.r suffix6483 = some suffix6516 := by decide +kernel

private theorem ok_root_8_2_10_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.l suffix6516 = some suffix6534 := by decide +kernel

private theorem ok_root_8_2_10_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.r suffix6534 = some suffix6567 := by decide +kernel

private theorem ok_root_8_2_10_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.l suffix6567 = some suffix6568 := by decide +kernel

private theorem ok_root_8_2_10_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.r suffix6568 = some suffix6595 := by decide +kernel

private theorem ok_root_8_2_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.r T4_2.l T5_10.r suffix6199 = some suffix6595 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_9.l T3_8.r T4_2.l T5_10.r suffix6200 = some suffix6595
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6293)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6233)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6225)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6201)
            · exact ok_root_8_2_10_b5_b0
            · exact ok_root_8_2_10_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6224)
            · exact ok_root_8_2_10_b5_b2
            · exact ok_root_8_2_10_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6226)
            · exact ok_root_8_2_10_b5_b4
            · exact ok_root_8_2_10_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6232)
            · exact ok_root_8_2_10_b5_b6
            · exact ok_root_8_2_10_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6269)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6234)
            · exact ok_root_8_2_10_b5_b8
            · exact ok_root_8_2_10_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6268)
            · exact ok_root_8_2_10_b5_b10
            · exact ok_root_8_2_10_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6270)
            · exact ok_root_8_2_10_b5_b12
            · exact ok_root_8_2_10_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6292)
            · exact ok_root_8_2_10_b5_b14
            · exact ok_root_8_2_10_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6325)
            · exact ok_root_8_2_10_b5_b16
            · exact ok_root_8_2_10_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6359)
            · exact ok_root_8_2_10_b5_b18
            · exact ok_root_8_2_10_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6371)
            · exact ok_root_8_2_10_b5_b20
            · exact ok_root_8_2_10_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6401)
            · exact ok_root_8_2_10_b5_b22
            · exact ok_root_8_2_10_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6516)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6449)
            · exact ok_root_8_2_10_b5_b24
            · exact ok_root_8_2_10_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6483)
            · exact ok_root_8_2_10_b5_b26
            · exact ok_root_8_2_10_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6534)
            · exact ok_root_8_2_10_b5_b28
            · exact ok_root_8_2_10_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6568)
            · exact ok_root_8_2_10_b5_b30
            · exact ok_root_8_2_10_b5_b31

private theorem ok_root_8_2_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.r T4_2.r T5_10.l suffix6595 = some suffix6595 := by decide +kernel

private theorem ok_root_8_2_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.r T4_2.r T5_10.r suffix6595 = some suffix6602 := by decide +kernel

private theorem ok_root_8_2_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.l T4_2.l T5_10.l suffix6602 = some suffix6603 := by decide +kernel

private theorem ok_root_8_2_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.l T4_2.l T5_10.r suffix6603 = some suffix6652 := by decide +kernel

private theorem ok_root_8_2_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.l T4_2.r T5_10.l suffix6652 = some suffix6652 := by decide +kernel

private theorem ok_root_8_2_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.l T4_2.r T5_10.r suffix6652 = some suffix6653 := by decide +kernel

private theorem ok_root_8_2_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.r T4_2.l T5_10.l suffix6653 = some suffix6654 := by decide +kernel

private theorem ok_root_8_2_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.r T4_2.l T5_10.r suffix6654 = some suffix6825 := by decide +kernel

private theorem ok_root_8_2_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.r T4_2.r T5_10.l suffix6825 = some suffix6825 := by decide +kernel

private theorem ok_root_8_2_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.r T4_2.r T5_10.r suffix6825 = some suffix6828 := by decide +kernel

private theorem ok_root_8_2_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.l T4_2.l T5_10.l suffix6828 = some suffix6829 := by decide +kernel

private theorem ok_root_8_2_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.l T4_2.l T5_10.r suffix6829 = some suffix6942 := by decide +kernel

private theorem ok_root_8_2_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.l T4_2.r T5_10.l suffix6942 = some suffix6943 := by decide +kernel

private theorem ok_root_8_2_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.l T4_2.r T5_10.r suffix6943 = some suffix6950 := by decide +kernel

private theorem ok_root_8_2_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_10.l suffix6950 = some suffix6951 := by decide +kernel

private theorem ok_root_8_2_10_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.l suffix6952 = some suffix6953 := by decide +kernel

private theorem ok_root_8_2_10_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.r suffix6953 = some suffix6986 := by decide +kernel

private theorem ok_root_8_2_10_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.l suffix6986 = some suffix6987 := by decide +kernel

private theorem ok_root_8_2_10_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.r suffix6987 = some suffix6988 := by decide +kernel

private theorem ok_root_8_2_10_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.l suffix6988 = some suffix7000 := by decide +kernel

private theorem ok_root_8_2_10_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.r suffix7000 = some suffix7029 := by decide +kernel

private theorem ok_root_8_2_10_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.l suffix7029 = some suffix7030 := by decide +kernel

private theorem ok_root_8_2_10_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.r suffix7030 = some suffix7061 := by decide +kernel

private theorem ok_root_8_2_10_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.l suffix7061 = some suffix7062 := by decide +kernel

private theorem ok_root_8_2_10_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.r suffix7062 = some suffix7095 := by decide +kernel

private theorem ok_root_8_2_10_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.l suffix7095 = some suffix7096 := by decide +kernel

private theorem ok_root_8_2_10_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.r suffix7096 = some suffix7129 := by decide +kernel

private theorem ok_root_8_2_10_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.l suffix7129 = some suffix7130 := by decide +kernel

private theorem ok_root_8_2_10_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.r suffix7130 = some suffix7163 := by decide +kernel

private theorem ok_root_8_2_10_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.l suffix7163 = some suffix7164 := by decide +kernel

private theorem ok_root_8_2_10_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.r suffix7164 = some suffix7197 := by decide +kernel

private theorem ok_root_8_2_10_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.l suffix7197 = some suffix7198 := by decide +kernel

private theorem ok_root_8_2_10_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.r suffix7198 = some suffix7199 := by decide +kernel

private theorem ok_root_8_2_10_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.l suffix7199 = some suffix7200 := by decide +kernel

private theorem ok_root_8_2_10_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.r suffix7200 = some suffix7201 := by decide +kernel

private theorem ok_root_8_2_10_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.l suffix7201 = some suffix7202 := by decide +kernel

private theorem ok_root_8_2_10_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.r suffix7202 = some suffix7203 := by decide +kernel

private theorem ok_root_8_2_10_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.l suffix7203 = some suffix7204 := by decide +kernel

private theorem ok_root_8_2_10_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.r suffix7204 = some suffix7205 := by decide +kernel

private theorem ok_root_8_2_10_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.l suffix7205 = some suffix7206 := by decide +kernel

private theorem ok_root_8_2_10_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.r suffix7206 = some suffix7239 := by decide +kernel

private theorem ok_root_8_2_10_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.l suffix7239 = some suffix7240 := by decide +kernel

private theorem ok_root_8_2_10_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.r suffix7240 = some suffix7273 := by decide +kernel

private theorem ok_root_8_2_10_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.l suffix7273 = some suffix7274 := by decide +kernel

private theorem ok_root_8_2_10_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.r suffix7274 = some suffix7303 := by decide +kernel

private theorem ok_root_8_2_10_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.l suffix7303 = some suffix7304 := by decide +kernel

private theorem ok_root_8_2_10_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.r suffix7304 = some suffix7337 := by decide +kernel

private theorem ok_root_8_2_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_10.r suffix6951 = some suffix7337 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.l T3_8.r T4_2.l T5_10.r suffix6952 = some suffix7337
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7197)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7061)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6988)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6953)
            · exact ok_root_8_2_10_b21_b0
            · exact ok_root_8_2_10_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6987)
            · exact ok_root_8_2_10_b21_b2
            · exact ok_root_8_2_10_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7000)
            · exact ok_root_8_2_10_b21_b4
            · exact ok_root_8_2_10_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7030)
            · exact ok_root_8_2_10_b21_b6
            · exact ok_root_8_2_10_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7129)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7062)
            · exact ok_root_8_2_10_b21_b8
            · exact ok_root_8_2_10_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7096)
            · exact ok_root_8_2_10_b21_b10
            · exact ok_root_8_2_10_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7130)
            · exact ok_root_8_2_10_b21_b12
            · exact ok_root_8_2_10_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7164)
            · exact ok_root_8_2_10_b21_b14
            · exact ok_root_8_2_10_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7201)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7198)
            · exact ok_root_8_2_10_b21_b16
            · exact ok_root_8_2_10_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
            · exact ok_root_8_2_10_b21_b18
            · exact ok_root_8_2_10_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7202)
            · exact ok_root_8_2_10_b21_b20
            · exact ok_root_8_2_10_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
            · exact ok_root_8_2_10_b21_b22
            · exact ok_root_8_2_10_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
            · exact ok_root_8_2_10_b21_b24
            · exact ok_root_8_2_10_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7240)
            · exact ok_root_8_2_10_b21_b26
            · exact ok_root_8_2_10_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7274)
            · exact ok_root_8_2_10_b21_b28
            · exact ok_root_8_2_10_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7304)
            · exact ok_root_8_2_10_b21_b30
            · exact ok_root_8_2_10_b21_b31

private theorem ok_root_8_2_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_10.l suffix7337 = some suffix7338 := by decide +kernel

private theorem ok_root_8_2_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_10.r suffix7338 = some suffix7361 := by decide +kernel

private theorem ok_root_8_2_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_10.l suffix7361 = some suffix7362 := by decide +kernel

private theorem ok_root_8_2_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_10.r suffix7362 = some suffix7430 := by decide +kernel

private theorem ok_root_8_2_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_10.l suffix7430 = some suffix7430 := by decide +kernel

private theorem ok_root_8_2_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_10.r suffix7430 = some suffix7431 := by decide +kernel

private theorem ok_root_8_2_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.r T4_2.l T5_10.l suffix7431 = some suffix7432 := by decide +kernel

private theorem ok_root_8_2_10_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_10.r.l suffix7433 = some suffix7434 := by decide +kernel

private theorem ok_root_8_2_10_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_10.r.r suffix7434 = some suffix7467 := by decide +kernel

private theorem ok_root_8_2_10_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_10.r.l suffix7467 = some suffix7468 := by decide +kernel

private theorem ok_root_8_2_10_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_10.r.r suffix7468 = some suffix7501 := by decide +kernel

private theorem ok_root_8_2_10_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_10.r.l suffix7501 = some suffix7502 := by decide +kernel

private theorem ok_root_8_2_10_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_10.r.r suffix7502 = some suffix7535 := by decide +kernel

private theorem ok_root_8_2_10_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_10.r.l suffix7535 = some suffix7536 := by decide +kernel

private theorem ok_root_8_2_10_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_10.r.r suffix7536 = some suffix7569 := by decide +kernel

private theorem ok_root_8_2_10_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_10.r.l suffix7569 = some suffix7570 := by decide +kernel

private theorem ok_root_8_2_10_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_10.r.r suffix7570 = some suffix7571 := by decide +kernel

private theorem ok_root_8_2_10_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_10.r.l suffix7571 = some suffix7571 := by decide +kernel

private theorem ok_root_8_2_10_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_10.r.r suffix7571 = some suffix7572 := by decide +kernel

private theorem ok_root_8_2_10_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_10.r.l suffix7572 = some suffix7573 := by decide +kernel

private theorem ok_root_8_2_10_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_10.r.r suffix7573 = some suffix7574 := by decide +kernel

private theorem ok_root_8_2_10_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_10.r.l suffix7574 = some suffix7575 := by decide +kernel

private theorem ok_root_8_2_10_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_10.r.r suffix7575 = some suffix7576 := by decide +kernel

private theorem ok_root_8_2_10_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_10.r.l suffix7576 = some suffix7577 := by decide +kernel

private theorem ok_root_8_2_10_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_10.r.r suffix7577 = some suffix7608 := by decide +kernel

private theorem ok_root_8_2_10_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.r T5_10.r.l suffix7608 = some suffix7609 := by decide +kernel

private theorem ok_root_8_2_10_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.r T5_10.r.r suffix7609 = some suffix7640 := by decide +kernel

private theorem ok_root_8_2_10_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.l T5_10.r.l suffix7640 = some suffix7641 := by decide +kernel

private theorem ok_root_8_2_10_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.l T5_10.r.r suffix7641 = some suffix7674 := by decide +kernel

private theorem ok_root_8_2_10_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.r T5_10.r.l suffix7674 = some suffix7675 := by decide +kernel

private theorem ok_root_8_2_10_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.r T5_10.r.r suffix7675 = some suffix7708 := by decide +kernel

private theorem ok_root_8_2_10_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.l T5_10.r.l suffix7708 = some suffix7708 := by decide +kernel

private theorem ok_root_8_2_10_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.l T5_10.r.r suffix7708 = some suffix7709 := by decide +kernel

private theorem ok_root_8_2_10_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.r T5_10.r.l suffix7709 = some suffix7709 := by decide +kernel

private theorem ok_root_8_2_10_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.r T5_10.r.r suffix7709 = some suffix7710 := by decide +kernel

private theorem ok_root_8_2_10_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.l T5_10.r.l suffix7710 = some suffix7710 := by decide +kernel

private theorem ok_root_8_2_10_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.l T5_10.r.r suffix7710 = some suffix7711 := by decide +kernel

private theorem ok_root_8_2_10_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.r T5_10.r.l suffix7711 = some suffix7711 := by decide +kernel

private theorem ok_root_8_2_10_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.r T5_10.r.r suffix7711 = some suffix7712 := by decide +kernel

private theorem ok_root_8_2_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.r T4_2.l T5_10.r suffix7432 = some suffix7712 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_8.r T4_2.l T5_10.r suffix7433 = some suffix7712
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7576)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7434)
            · exact ok_root_8_2_10_b29_b0
            · exact ok_root_8_2_10_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7468)
            · exact ok_root_8_2_10_b29_b2
            · exact ok_root_8_2_10_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7535)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7502)
            · exact ok_root_8_2_10_b29_b4
            · exact ok_root_8_2_10_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7536)
            · exact ok_root_8_2_10_b29_b6
            · exact ok_root_8_2_10_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7572)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7570)
            · exact ok_root_8_2_10_b29_b8
            · exact ok_root_8_2_10_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
            · exact ok_root_8_2_10_b29_b10
            · exact ok_root_8_2_10_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7573)
            · exact ok_root_8_2_10_b29_b12
            · exact ok_root_8_2_10_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7575)
            · exact ok_root_8_2_10_b29_b14
            · exact ok_root_8_2_10_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7708)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7640)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7577)
            · exact ok_root_8_2_10_b29_b16
            · exact ok_root_8_2_10_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7609)
            · exact ok_root_8_2_10_b29_b18
            · exact ok_root_8_2_10_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7641)
            · exact ok_root_8_2_10_b29_b20
            · exact ok_root_8_2_10_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7675)
            · exact ok_root_8_2_10_b29_b22
            · exact ok_root_8_2_10_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7708)
            · exact ok_root_8_2_10_b29_b24
            · exact ok_root_8_2_10_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7709)
            · exact ok_root_8_2_10_b29_b26
            · exact ok_root_8_2_10_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7710)
            · exact ok_root_8_2_10_b29_b28
            · exact ok_root_8_2_10_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7711)
            · exact ok_root_8_2_10_b29_b30
            · exact ok_root_8_2_10_b29_b31

private theorem ok_root_8_2_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.r T4_2.r T5_10.l suffix7712 = some suffix7712 := by decide +kernel

private theorem ok_root_8_2_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.r T4_2.r T5_10.r suffix7712 = some suffix7729 := by decide +kernel

private theorem ok_root_8_2_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add T4_2.v).add T5_10.v) T1_6 T2_9 T3_8 T4_2 T5_10 suffix6059 = some suffix7729 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_8 T4_2 T5_10 suffix6060 = some suffix7729
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6828)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6602)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6069)
            · exact ok_root_8_2_10_b0
            · exact ok_root_8_2_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6193)
            · exact ok_root_8_2_10_b2
            · exact ok_root_8_2_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6199)
            · exact ok_root_8_2_10_b4
            · exact ok_root_8_2_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6595)
            · exact ok_root_8_2_10_b6
            · exact ok_root_8_2_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6603)
            · exact ok_root_8_2_10_b8
            · exact ok_root_8_2_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6652)
            · exact ok_root_8_2_10_b10
            · exact ok_root_8_2_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6654)
            · exact ok_root_8_2_10_b12
            · exact ok_root_8_2_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6825)
            · exact ok_root_8_2_10_b14
            · exact ok_root_8_2_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7361)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6950)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
            · exact ok_root_8_2_10_b16
            · exact ok_root_8_2_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
            · exact ok_root_8_2_10_b18
            · exact ok_root_8_2_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
            · exact ok_root_8_2_10_b20
            · exact ok_root_8_2_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7338)
            · exact ok_root_8_2_10_b22
            · exact ok_root_8_2_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7362)
            · exact ok_root_8_2_10_b24
            · exact ok_root_8_2_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7430)
            · exact ok_root_8_2_10_b26
            · exact ok_root_8_2_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7432)
            · exact ok_root_8_2_10_b28
            · exact ok_root_8_2_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7712)
            · exact ok_root_8_2_10_b30
            · exact ok_root_8_2_10_b31

private theorem ok_root_8_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.l T4_2.l T5_11.l suffix7730 = some suffix7778 := by decide +kernel

private theorem ok_root_8_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.l T4_2.l T5_11.r suffix7778 = some suffix7779 := by decide +kernel

private theorem ok_root_8_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.l T4_2.r T5_11.l suffix7779 = some suffix7780 := by decide +kernel

private theorem ok_root_8_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.l T4_2.r T5_11.r suffix7780 = some suffix7780 := by decide +kernel

private theorem ok_root_8_2_11_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_2.l.l T5_11.l.l suffix7781 = some suffix7782 := by decide +kernel

private theorem ok_root_8_2_11_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_2.l.l T5_11.l.r suffix7782 = some suffix7783 := by decide +kernel

private theorem ok_root_8_2_11_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_2.l.r T5_11.l.l suffix7783 = some suffix7784 := by decide +kernel

private theorem ok_root_8_2_11_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_2.l.r T5_11.l.r suffix7784 = some suffix7784 := by decide +kernel

private theorem ok_root_8_2_11_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_2.l.l T5_11.l.l suffix7784 = some suffix7785 := by decide +kernel

private theorem ok_root_8_2_11_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_2.l.l T5_11.l.r suffix7785 = some suffix7786 := by decide +kernel

private theorem ok_root_8_2_11_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_2.l.r T5_11.l.l suffix7786 = some suffix7787 := by decide +kernel

private theorem ok_root_8_2_11_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_2.l.r T5_11.l.r suffix7787 = some suffix7787 := by decide +kernel

private theorem ok_root_8_2_11_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_2.l.l T5_11.l.l suffix7787 = some suffix7819 := by decide +kernel

private theorem ok_root_8_2_11_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_2.l.l T5_11.l.r suffix7819 = some suffix7820 := by decide +kernel

private theorem ok_root_8_2_11_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_2.l.r T5_11.l.l suffix7820 = some suffix7821 := by decide +kernel

private theorem ok_root_8_2_11_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_2.l.r T5_11.l.r suffix7821 = some suffix7822 := by decide +kernel

private theorem ok_root_8_2_11_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_2.l.l T5_11.l.l suffix7822 = some suffix7848 := by decide +kernel

private theorem ok_root_8_2_11_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_2.l.l T5_11.l.r suffix7848 = some suffix7849 := by decide +kernel

private theorem ok_root_8_2_11_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_2.l.r T5_11.l.l suffix7849 = some suffix7850 := by decide +kernel

private theorem ok_root_8_2_11_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_2.l.r T5_11.l.r suffix7850 = some suffix7851 := by decide +kernel

private theorem ok_root_8_2_11_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_2.l.l T5_11.l.l suffix7851 = some suffix7878 := by decide +kernel

private theorem ok_root_8_2_11_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_2.l.l T5_11.l.r suffix7878 = some suffix7879 := by decide +kernel

private theorem ok_root_8_2_11_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_2.l.r T5_11.l.l suffix7879 = some suffix7880 := by decide +kernel

private theorem ok_root_8_2_11_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_2.l.r T5_11.l.r suffix7880 = some suffix7881 := by decide +kernel

private theorem ok_root_8_2_11_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_2.l.l T5_11.l.l suffix7881 = some suffix7906 := by decide +kernel

private theorem ok_root_8_2_11_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_2.l.l T5_11.l.r suffix7906 = some suffix7907 := by decide +kernel

private theorem ok_root_8_2_11_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_2.l.r T5_11.l.l suffix7907 = some suffix7908 := by decide +kernel

private theorem ok_root_8_2_11_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_2.l.r T5_11.l.r suffix7908 = some suffix7909 := by decide +kernel

private theorem ok_root_8_2_11_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_2.l.l T5_11.l.l suffix7909 = some suffix7942 := by decide +kernel

private theorem ok_root_8_2_11_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_2.l.l T5_11.l.r suffix7942 = some suffix7973 := by decide +kernel

private theorem ok_root_8_2_11_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_2.l.r T5_11.l.l suffix7973 = some suffix8005 := by decide +kernel

private theorem ok_root_8_2_11_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_2.l.r T5_11.l.r suffix8005 = some suffix8006 := by decide +kernel

private theorem ok_root_8_2_11_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_2.l.l T5_11.l.l suffix8006 = some suffix8039 := by decide +kernel

private theorem ok_root_8_2_11_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_2.l.l T5_11.l.r suffix8039 = some suffix8072 := by decide +kernel

private theorem ok_root_8_2_11_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_2.l.r T5_11.l.l suffix8072 = some suffix8105 := by decide +kernel

private theorem ok_root_8_2_11_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_2.l.r T5_11.l.r suffix8105 = some suffix8106 := by decide +kernel

private theorem ok_root_8_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.r T4_2.l T5_11.l suffix7780 = some suffix8106 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_9.l T3_8.r T4_2.l T5_11.l suffix7781 = some suffix8106
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7851)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7787)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7782)
            · exact ok_root_8_2_11_b4_b0
            · exact ok_root_8_2_11_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7784)
            · exact ok_root_8_2_11_b4_b2
            · exact ok_root_8_2_11_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7785)
            · exact ok_root_8_2_11_b4_b4
            · exact ok_root_8_2_11_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7787)
            · exact ok_root_8_2_11_b4_b6
            · exact ok_root_8_2_11_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7819)
            · exact ok_root_8_2_11_b4_b8
            · exact ok_root_8_2_11_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7821)
            · exact ok_root_8_2_11_b4_b10
            · exact ok_root_8_2_11_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7848)
            · exact ok_root_8_2_11_b4_b12
            · exact ok_root_8_2_11_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7850)
            · exact ok_root_8_2_11_b4_b14
            · exact ok_root_8_2_11_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7909)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7881)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7878)
            · exact ok_root_8_2_11_b4_b16
            · exact ok_root_8_2_11_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7880)
            · exact ok_root_8_2_11_b4_b18
            · exact ok_root_8_2_11_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7906)
            · exact ok_root_8_2_11_b4_b20
            · exact ok_root_8_2_11_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7908)
            · exact ok_root_8_2_11_b4_b22
            · exact ok_root_8_2_11_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8006)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7942)
            · exact ok_root_8_2_11_b4_b24
            · exact ok_root_8_2_11_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8005)
            · exact ok_root_8_2_11_b4_b26
            · exact ok_root_8_2_11_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8039)
            · exact ok_root_8_2_11_b4_b28
            · exact ok_root_8_2_11_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8105)
            · exact ok_root_8_2_11_b4_b30
            · exact ok_root_8_2_11_b4_b31

private theorem ok_root_8_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.r T4_2.l T5_11.r suffix8106 = some suffix8107 := by decide +kernel

private theorem ok_root_8_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.r T4_2.r T5_11.l suffix8107 = some suffix8114 := by decide +kernel

private theorem ok_root_8_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.r T4_2.r T5_11.r suffix8114 = some suffix8115 := by decide +kernel

private theorem ok_root_8_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.l T4_2.l T5_11.l suffix8115 = some suffix8237 := by decide +kernel

private theorem ok_root_8_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.l T4_2.l T5_11.r suffix8237 = some suffix8243 := by decide +kernel

private theorem ok_root_8_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.l T4_2.r T5_11.l suffix8243 = some suffix8245 := by decide +kernel

private theorem ok_root_8_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.l T4_2.r T5_11.r suffix8245 = some suffix8245 := by decide +kernel

private theorem ok_root_8_2_11_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.l suffix8246 = some suffix8279 := by decide +kernel

private theorem ok_root_8_2_11_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.r suffix8279 = some suffix8280 := by decide +kernel

private theorem ok_root_8_2_11_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.l suffix8280 = some suffix8281 := by decide +kernel

private theorem ok_root_8_2_11_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.r suffix8281 = some suffix8282 := by decide +kernel

private theorem ok_root_8_2_11_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.l suffix8282 = some suffix8314 := by decide +kernel

private theorem ok_root_8_2_11_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.r suffix8314 = some suffix8346 := by decide +kernel

private theorem ok_root_8_2_11_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.l suffix8346 = some suffix8347 := by decide +kernel

private theorem ok_root_8_2_11_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.r suffix8347 = some suffix8348 := by decide +kernel

private theorem ok_root_8_2_11_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.l suffix8348 = some suffix8349 := by decide +kernel

private theorem ok_root_8_2_11_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.r suffix8349 = some suffix8350 := by decide +kernel

private theorem ok_root_8_2_11_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.l suffix8350 = some suffix8351 := by decide +kernel

private theorem ok_root_8_2_11_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.r suffix8351 = some suffix8352 := by decide +kernel

private theorem ok_root_8_2_11_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.l suffix8352 = some suffix8353 := by decide +kernel

private theorem ok_root_8_2_11_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.r suffix8353 = some suffix8354 := by decide +kernel

private theorem ok_root_8_2_11_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.l suffix8354 = some suffix8355 := by decide +kernel

private theorem ok_root_8_2_11_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.r suffix8355 = some suffix8356 := by decide +kernel

private theorem ok_root_8_2_11_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.l suffix8356 = some suffix8389 := by decide +kernel

private theorem ok_root_8_2_11_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.r suffix8389 = some suffix8422 := by decide +kernel

private theorem ok_root_8_2_11_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.l suffix8422 = some suffix8455 := by decide +kernel

private theorem ok_root_8_2_11_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.r suffix8455 = some suffix8486 := by decide +kernel

private theorem ok_root_8_2_11_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.l suffix8486 = some suffix8519 := by decide +kernel

private theorem ok_root_8_2_11_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.r suffix8519 = some suffix8552 := by decide +kernel

private theorem ok_root_8_2_11_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.l suffix8552 = some suffix8585 := by decide +kernel

private theorem ok_root_8_2_11_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.r suffix8585 = some suffix8618 := by decide +kernel

private theorem ok_root_8_2_11_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.l suffix8618 = some suffix8651 := by decide +kernel

private theorem ok_root_8_2_11_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.r suffix8651 = some suffix8684 := by decide +kernel

private theorem ok_root_8_2_11_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.l suffix8684 = some suffix8710 := by decide +kernel

private theorem ok_root_8_2_11_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.r suffix8710 = some suffix8739 := by decide +kernel

private theorem ok_root_8_2_11_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.l suffix8739 = some suffix8772 := by decide +kernel

private theorem ok_root_8_2_11_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.r suffix8772 = some suffix8805 := by decide +kernel

private theorem ok_root_8_2_11_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.l suffix8805 = some suffix8836 := by decide +kernel

private theorem ok_root_8_2_11_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.r suffix8836 = some suffix8869 := by decide +kernel

private theorem ok_root_8_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.r T4_2.l T5_11.l suffix8245 = some suffix8869 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_9.r T3_8.r T4_2.l T5_11.l suffix8246 = some suffix8869
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8356)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8348)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8282)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8279)
            · exact ok_root_8_2_11_b12_b0
            · exact ok_root_8_2_11_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8281)
            · exact ok_root_8_2_11_b12_b2
            · exact ok_root_8_2_11_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8314)
            · exact ok_root_8_2_11_b12_b4
            · exact ok_root_8_2_11_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8347)
            · exact ok_root_8_2_11_b12_b6
            · exact ok_root_8_2_11_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8352)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8349)
            · exact ok_root_8_2_11_b12_b8
            · exact ok_root_8_2_11_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8351)
            · exact ok_root_8_2_11_b12_b10
            · exact ok_root_8_2_11_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8353)
            · exact ok_root_8_2_11_b12_b12
            · exact ok_root_8_2_11_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8355)
            · exact ok_root_8_2_11_b12_b14
            · exact ok_root_8_2_11_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8618)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8389)
            · exact ok_root_8_2_11_b12_b16
            · exact ok_root_8_2_11_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8455)
            · exact ok_root_8_2_11_b12_b18
            · exact ok_root_8_2_11_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8519)
            · exact ok_root_8_2_11_b12_b20
            · exact ok_root_8_2_11_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8585)
            · exact ok_root_8_2_11_b12_b22
            · exact ok_root_8_2_11_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8651)
            · exact ok_root_8_2_11_b12_b24
            · exact ok_root_8_2_11_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8710)
            · exact ok_root_8_2_11_b12_b26
            · exact ok_root_8_2_11_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8772)
            · exact ok_root_8_2_11_b12_b28
            · exact ok_root_8_2_11_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8836)
            · exact ok_root_8_2_11_b12_b30
            · exact ok_root_8_2_11_b12_b31

private theorem ok_root_8_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.r T4_2.l T5_11.r suffix8869 = some suffix9011 := by decide +kernel

private theorem ok_root_8_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.r T4_2.r T5_11.l suffix9011 = some suffix9020 := by decide +kernel

private theorem ok_root_8_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.r T4_2.r T5_11.r suffix9020 = some suffix9024 := by decide +kernel

private theorem ok_root_8_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.l T4_2.l T5_11.l suffix9024 = some suffix9104 := by decide +kernel

private theorem ok_root_8_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.l T4_2.l T5_11.r suffix9104 = some suffix9105 := by decide +kernel

private theorem ok_root_8_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.l T4_2.r T5_11.l suffix9105 = some suffix9109 := by decide +kernel

private theorem ok_root_8_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.l T4_2.r T5_11.r suffix9109 = some suffix9109 := by decide +kernel

private theorem ok_root_8_2_11_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.l T5_11.l.l suffix9110 = some suffix9138 := by decide +kernel

private theorem ok_root_8_2_11_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.l T5_11.l.r suffix9138 = some suffix9139 := by decide +kernel

private theorem ok_root_8_2_11_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.r T5_11.l.l suffix9139 = some suffix9163 := by decide +kernel

private theorem ok_root_8_2_11_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.r T5_11.l.r suffix9163 = some suffix9164 := by decide +kernel

private theorem ok_root_8_2_11_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.l T5_11.l.l suffix9164 = some suffix9194 := by decide +kernel

private theorem ok_root_8_2_11_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.l T5_11.l.r suffix9194 = some suffix9195 := by decide +kernel

private theorem ok_root_8_2_11_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.r T5_11.l.l suffix9195 = some suffix9196 := by decide +kernel

private theorem ok_root_8_2_11_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.r T5_11.l.r suffix9196 = some suffix9197 := by decide +kernel

private theorem ok_root_8_2_11_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.l T5_11.l.l suffix9197 = some suffix9230 := by decide +kernel

private theorem ok_root_8_2_11_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.l T5_11.l.r suffix9230 = some suffix9261 := by decide +kernel

private theorem ok_root_8_2_11_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.r T5_11.l.l suffix9261 = some suffix9294 := by decide +kernel

private theorem ok_root_8_2_11_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.r T5_11.l.r suffix9294 = some suffix9323 := by decide +kernel

private theorem ok_root_8_2_11_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.l T5_11.l.l suffix9323 = some suffix9356 := by decide +kernel

private theorem ok_root_8_2_11_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.l T5_11.l.r suffix9356 = some suffix9389 := by decide +kernel

private theorem ok_root_8_2_11_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.r T5_11.l.l suffix9389 = some suffix9422 := by decide +kernel

private theorem ok_root_8_2_11_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.r T5_11.l.r suffix9422 = some suffix9455 := by decide +kernel

private theorem ok_root_8_2_11_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.l T5_11.l.l suffix9455 = some suffix9456 := by decide +kernel

private theorem ok_root_8_2_11_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.l T5_11.l.r suffix9456 = some suffix9457 := by decide +kernel

private theorem ok_root_8_2_11_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.r T5_11.l.l suffix9457 = some suffix9458 := by decide +kernel

private theorem ok_root_8_2_11_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.r T5_11.l.r suffix9458 = some suffix9459 := by decide +kernel

private theorem ok_root_8_2_11_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.l T5_11.l.l suffix9459 = some suffix9460 := by decide +kernel

private theorem ok_root_8_2_11_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.l T5_11.l.r suffix9460 = some suffix9461 := by decide +kernel

private theorem ok_root_8_2_11_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.r T5_11.l.l suffix9461 = some suffix9462 := by decide +kernel

private theorem ok_root_8_2_11_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.r T5_11.l.r suffix9462 = some suffix9463 := by decide +kernel

private theorem ok_root_8_2_11_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.l T5_11.l.l suffix9463 = some suffix9495 := by decide +kernel

private theorem ok_root_8_2_11_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.l T5_11.l.r suffix9495 = some suffix9511 := by decide +kernel

private theorem ok_root_8_2_11_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.r T5_11.l.l suffix9511 = some suffix9542 := by decide +kernel

private theorem ok_root_8_2_11_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.r T5_11.l.r suffix9542 = some suffix9553 := by decide +kernel

private theorem ok_root_8_2_11_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.l T5_11.l.l suffix9553 = some suffix9586 := by decide +kernel

private theorem ok_root_8_2_11_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.l T5_11.l.r suffix9586 = some suffix9616 := by decide +kernel

private theorem ok_root_8_2_11_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.r T5_11.l.l suffix9616 = some suffix9649 := by decide +kernel

private theorem ok_root_8_2_11_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.r T5_11.l.r suffix9649 = some suffix9681 := by decide +kernel

private theorem ok_root_8_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_11.l suffix9109 = some suffix9681 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.l T3_8.r T4_2.l T5_11.l suffix9110 = some suffix9681
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9455)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9197)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9138)
            · exact ok_root_8_2_11_b20_b0
            · exact ok_root_8_2_11_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9163)
            · exact ok_root_8_2_11_b20_b2
            · exact ok_root_8_2_11_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9194)
            · exact ok_root_8_2_11_b20_b4
            · exact ok_root_8_2_11_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9196)
            · exact ok_root_8_2_11_b20_b6
            · exact ok_root_8_2_11_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9230)
            · exact ok_root_8_2_11_b20_b8
            · exact ok_root_8_2_11_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9294)
            · exact ok_root_8_2_11_b20_b10
            · exact ok_root_8_2_11_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9356)
            · exact ok_root_8_2_11_b20_b12
            · exact ok_root_8_2_11_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9422)
            · exact ok_root_8_2_11_b20_b14
            · exact ok_root_8_2_11_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9463)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9459)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9456)
            · exact ok_root_8_2_11_b20_b16
            · exact ok_root_8_2_11_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9458)
            · exact ok_root_8_2_11_b20_b18
            · exact ok_root_8_2_11_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9460)
            · exact ok_root_8_2_11_b20_b20
            · exact ok_root_8_2_11_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9462)
            · exact ok_root_8_2_11_b20_b22
            · exact ok_root_8_2_11_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9553)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9495)
            · exact ok_root_8_2_11_b20_b24
            · exact ok_root_8_2_11_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9542)
            · exact ok_root_8_2_11_b20_b26
            · exact ok_root_8_2_11_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9586)
            · exact ok_root_8_2_11_b20_b28
            · exact ok_root_8_2_11_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9649)
            · exact ok_root_8_2_11_b20_b30
            · exact ok_root_8_2_11_b20_b31

private theorem ok_root_8_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_11.r suffix9681 = some suffix9689 := by decide +kernel

private theorem ok_root_8_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_11.l suffix9689 = some suffix9843 := by decide +kernel

private theorem ok_root_8_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_11.r suffix9843 = some suffix9846 := by decide +kernel

private theorem ok_root_8_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_11.l suffix9846 = some suffix10033 := by decide +kernel

private theorem ok_root_8_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_11.r suffix10033 = some suffix10038 := by decide +kernel

private theorem ok_root_8_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_11.l suffix10038 = some suffix10046 := by decide +kernel

private theorem ok_root_8_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_11.r suffix10046 = some suffix10047 := by decide +kernel

private theorem ok_root_8_2_11_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.l suffix10048 = some suffix10081 := by decide +kernel

private theorem ok_root_8_2_11_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.r suffix10081 = some suffix10114 := by decide +kernel

private theorem ok_root_8_2_11_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.l suffix10114 = some suffix10147 := by decide +kernel

private theorem ok_root_8_2_11_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.r suffix10147 = some suffix10180 := by decide +kernel

private theorem ok_root_8_2_11_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.l suffix10180 = some suffix10213 := by decide +kernel

private theorem ok_root_8_2_11_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.r suffix10213 = some suffix10246 := by decide +kernel

private theorem ok_root_8_2_11_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.l suffix10246 = some suffix10279 := by decide +kernel

private theorem ok_root_8_2_11_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.r suffix10279 = some suffix10312 := by decide +kernel

private theorem ok_root_8_2_11_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.l suffix10312 = some suffix10345 := by decide +kernel

private theorem ok_root_8_2_11_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.r suffix10345 = some suffix10378 := by decide +kernel

private theorem ok_root_8_2_11_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.l suffix10378 = some suffix10411 := by decide +kernel

private theorem ok_root_8_2_11_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.r suffix10411 = some suffix10444 := by decide +kernel

private theorem ok_root_8_2_11_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.l suffix10444 = some suffix10477 := by decide +kernel

private theorem ok_root_8_2_11_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.r suffix10477 = some suffix10510 := by decide +kernel

private theorem ok_root_8_2_11_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.l suffix10510 = some suffix10543 := by decide +kernel

private theorem ok_root_8_2_11_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.r suffix10543 = some suffix10576 := by decide +kernel

private theorem ok_root_8_2_11_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.l suffix10576 = some suffix10609 := by decide +kernel

private theorem ok_root_8_2_11_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.r suffix10609 = some suffix10639 := by decide +kernel

private theorem ok_root_8_2_11_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.l suffix10639 = some suffix10672 := by decide +kernel

private theorem ok_root_8_2_11_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.r suffix10672 = some suffix10703 := by decide +kernel

private theorem ok_root_8_2_11_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.l suffix10703 = some suffix10736 := by decide +kernel

private theorem ok_root_8_2_11_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.r suffix10736 = some suffix10769 := by decide +kernel

private theorem ok_root_8_2_11_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.l suffix10769 = some suffix10802 := by decide +kernel

private theorem ok_root_8_2_11_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.r suffix10802 = some suffix10835 := by decide +kernel

private theorem ok_root_8_2_11_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.l suffix10835 = some suffix10865 := by decide +kernel

private theorem ok_root_8_2_11_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.r suffix10865 = some suffix10892 := by decide +kernel

private theorem ok_root_8_2_11_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.l suffix10892 = some suffix10923 := by decide +kernel

private theorem ok_root_8_2_11_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.r suffix10923 = some suffix10955 := by decide +kernel

private theorem ok_root_8_2_11_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.l suffix10955 = some suffix10988 := by decide +kernel

private theorem ok_root_8_2_11_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.r suffix10988 = some suffix11021 := by decide +kernel

private theorem ok_root_8_2_11_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.l suffix11021 = some suffix11054 := by decide +kernel

private theorem ok_root_8_2_11_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.r suffix11054 = some suffix11087 := by decide +kernel

private theorem ok_root_8_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.r T4_2.l T5_11.l suffix10047 = some suffix11087 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_8.r T4_2.l T5_11.l suffix10048 = some suffix11087
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10576)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10312)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10081)
            · exact ok_root_8_2_11_b28_b0
            · exact ok_root_8_2_11_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10147)
            · exact ok_root_8_2_11_b28_b2
            · exact ok_root_8_2_11_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10213)
            · exact ok_root_8_2_11_b28_b4
            · exact ok_root_8_2_11_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10279)
            · exact ok_root_8_2_11_b28_b6
            · exact ok_root_8_2_11_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10444)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10345)
            · exact ok_root_8_2_11_b28_b8
            · exact ok_root_8_2_11_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10411)
            · exact ok_root_8_2_11_b28_b10
            · exact ok_root_8_2_11_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10477)
            · exact ok_root_8_2_11_b28_b12
            · exact ok_root_8_2_11_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10543)
            · exact ok_root_8_2_11_b28_b14
            · exact ok_root_8_2_11_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10835)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10609)
            · exact ok_root_8_2_11_b28_b16
            · exact ok_root_8_2_11_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10672)
            · exact ok_root_8_2_11_b28_b18
            · exact ok_root_8_2_11_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10736)
            · exact ok_root_8_2_11_b28_b20
            · exact ok_root_8_2_11_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10802)
            · exact ok_root_8_2_11_b28_b22
            · exact ok_root_8_2_11_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10865)
            · exact ok_root_8_2_11_b28_b24
            · exact ok_root_8_2_11_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10923)
            · exact ok_root_8_2_11_b28_b26
            · exact ok_root_8_2_11_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10988)
            · exact ok_root_8_2_11_b28_b28
            · exact ok_root_8_2_11_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11054)
            · exact ok_root_8_2_11_b28_b30
            · exact ok_root_8_2_11_b28_b31

private theorem ok_root_8_2_11_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.r.l suffix11088 = some suffix11110 := by decide +kernel

private theorem ok_root_8_2_11_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.r.r suffix11110 = some suffix11110 := by decide +kernel

private theorem ok_root_8_2_11_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.r.l suffix11110 = some suffix11128 := by decide +kernel

private theorem ok_root_8_2_11_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.r.r suffix11128 = some suffix11128 := by decide +kernel

private theorem ok_root_8_2_11_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.r.l suffix11128 = some suffix11161 := by decide +kernel

private theorem ok_root_8_2_11_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.r.r suffix11161 = some suffix11162 := by decide +kernel

private theorem ok_root_8_2_11_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.r.l suffix11162 = some suffix11195 := by decide +kernel

private theorem ok_root_8_2_11_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.r.r suffix11195 = some suffix11196 := by decide +kernel

private theorem ok_root_8_2_11_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.r.l suffix11196 = some suffix11218 := by decide +kernel

private theorem ok_root_8_2_11_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.r.r suffix11218 = some suffix11219 := by decide +kernel

private theorem ok_root_8_2_11_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.r.l suffix11219 = some suffix11242 := by decide +kernel

private theorem ok_root_8_2_11_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.r.r suffix11242 = some suffix11243 := by decide +kernel

private theorem ok_root_8_2_11_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_11.r.l suffix11243 = some suffix11276 := by decide +kernel

private theorem ok_root_8_2_11_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_11.r.r suffix11276 = some suffix11277 := by decide +kernel

private theorem ok_root_8_2_11_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_11.r.l suffix11277 = some suffix11310 := by decide +kernel

private theorem ok_root_8_2_11_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_11.r.r suffix11310 = some suffix11311 := by decide +kernel

private theorem ok_root_8_2_11_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_11.r.l suffix11311 = some suffix11312 := by decide +kernel

private theorem ok_root_8_2_11_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_11.r.r suffix11312 = some suffix11312 := by decide +kernel

private theorem ok_root_8_2_11_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.r T5_11.r.l suffix11312 = some suffix11322 := by decide +kernel

private theorem ok_root_8_2_11_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.r T5_11.r.r suffix11322 = some suffix11322 := by decide +kernel

private theorem ok_root_8_2_11_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.l T5_11.r.l suffix11322 = some suffix11349 := by decide +kernel

private theorem ok_root_8_2_11_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.l T5_11.r.r suffix11349 = some suffix11350 := by decide +kernel

private theorem ok_root_8_2_11_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.r T5_11.r.l suffix11350 = some suffix11381 := by decide +kernel

private theorem ok_root_8_2_11_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.r T5_11.r.r suffix11381 = some suffix11382 := by decide +kernel

private theorem ok_root_8_2_11_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.l T5_11.r.l suffix11382 = some suffix11389 := by decide +kernel

private theorem ok_root_8_2_11_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.l T5_11.r.r suffix11389 = some suffix11389 := by decide +kernel

private theorem ok_root_8_2_11_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.r T5_11.r.l suffix11389 = some suffix11405 := by decide +kernel

private theorem ok_root_8_2_11_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.r T5_11.r.r suffix11405 = some suffix11406 := by decide +kernel

private theorem ok_root_8_2_11_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.l T5_11.r.l suffix11406 = some suffix11431 := by decide +kernel

private theorem ok_root_8_2_11_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.l T5_11.r.r suffix11431 = some suffix11432 := by decide +kernel

private theorem ok_root_8_2_11_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.r T5_11.r.l suffix11432 = some suffix11465 := by decide +kernel

private theorem ok_root_8_2_11_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.r T5_11.r.r suffix11465 = some suffix11479 := by decide +kernel

private theorem ok_root_8_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.r T4_2.l T5_11.r suffix11087 = some suffix11479 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_8.r T4_2.l T5_11.r suffix11088 = some suffix11479
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11311)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11196)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11110)
            · exact ok_root_8_2_11_b29_b0
            · exact ok_root_8_2_11_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11128)
            · exact ok_root_8_2_11_b29_b2
            · exact ok_root_8_2_11_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11161)
            · exact ok_root_8_2_11_b29_b4
            · exact ok_root_8_2_11_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11195)
            · exact ok_root_8_2_11_b29_b6
            · exact ok_root_8_2_11_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11218)
            · exact ok_root_8_2_11_b29_b8
            · exact ok_root_8_2_11_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11242)
            · exact ok_root_8_2_11_b29_b10
            · exact ok_root_8_2_11_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11276)
            · exact ok_root_8_2_11_b29_b12
            · exact ok_root_8_2_11_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11310)
            · exact ok_root_8_2_11_b29_b14
            · exact ok_root_8_2_11_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11382)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11312)
            · exact ok_root_8_2_11_b29_b16
            · exact ok_root_8_2_11_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11322)
            · exact ok_root_8_2_11_b29_b18
            · exact ok_root_8_2_11_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11349)
            · exact ok_root_8_2_11_b29_b20
            · exact ok_root_8_2_11_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11381)
            · exact ok_root_8_2_11_b29_b22
            · exact ok_root_8_2_11_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11406)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11389)
            · exact ok_root_8_2_11_b29_b24
            · exact ok_root_8_2_11_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11405)
            · exact ok_root_8_2_11_b29_b26
            · exact ok_root_8_2_11_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11431)
            · exact ok_root_8_2_11_b29_b28
            · exact ok_root_8_2_11_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11465)
            · exact ok_root_8_2_11_b29_b30
            · exact ok_root_8_2_11_b29_b31

private theorem ok_root_8_2_11_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.r.l T5_11.l.l suffix11480 = some suffix11508 := by decide +kernel

private theorem ok_root_8_2_11_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.r.l T5_11.l.r suffix11508 = some suffix11530 := by decide +kernel

private theorem ok_root_8_2_11_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.r.r T5_11.l.l suffix11530 = some suffix11531 := by decide +kernel

private theorem ok_root_8_2_11_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.r.r T5_11.l.r suffix11531 = some suffix11532 := by decide +kernel

private theorem ok_root_8_2_11_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.r.l T5_11.l.l suffix11532 = some suffix11565 := by decide +kernel

private theorem ok_root_8_2_11_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.r.l T5_11.l.r suffix11565 = some suffix11598 := by decide +kernel

private theorem ok_root_8_2_11_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.r.r T5_11.l.l suffix11598 = some suffix11599 := by decide +kernel

private theorem ok_root_8_2_11_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.r.r T5_11.l.r suffix11599 = some suffix11600 := by decide +kernel

private theorem ok_root_8_2_11_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.r.l T5_11.l.l suffix11600 = some suffix11601 := by decide +kernel

private theorem ok_root_8_2_11_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.r.l T5_11.l.r suffix11601 = some suffix11618 := by decide +kernel

private theorem ok_root_8_2_11_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.r.r T5_11.l.l suffix11618 = some suffix11618 := by decide +kernel

private theorem ok_root_8_2_11_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.r.r T5_11.l.r suffix11618 = some suffix11619 := by decide +kernel

private theorem ok_root_8_2_11_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.r.l T5_11.l.l suffix11619 = some suffix11648 := by decide +kernel

private theorem ok_root_8_2_11_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.r.l T5_11.l.r suffix11648 = some suffix11681 := by decide +kernel

private theorem ok_root_8_2_11_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.r.r T5_11.l.l suffix11681 = some suffix11682 := by decide +kernel

private theorem ok_root_8_2_11_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.r.r T5_11.l.r suffix11682 = some suffix11683 := by decide +kernel

private theorem ok_root_8_2_11_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.r.l T5_11.l.l suffix11683 = some suffix11711 := by decide +kernel

private theorem ok_root_8_2_11_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.r.l T5_11.l.r suffix11711 = some suffix11730 := by decide +kernel

private theorem ok_root_8_2_11_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.r.r T5_11.l.l suffix11730 = some suffix11731 := by decide +kernel

private theorem ok_root_8_2_11_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.r.r T5_11.l.r suffix11731 = some suffix11732 := by decide +kernel

private theorem ok_root_8_2_11_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.r.l T5_11.l.l suffix11732 = some suffix11765 := by decide +kernel

private theorem ok_root_8_2_11_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.r.l T5_11.l.r suffix11765 = some suffix11798 := by decide +kernel

private theorem ok_root_8_2_11_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.r.r T5_11.l.l suffix11798 = some suffix11799 := by decide +kernel

private theorem ok_root_8_2_11_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.r.r T5_11.l.r suffix11799 = some suffix11816 := by decide +kernel

private theorem ok_root_8_2_11_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.r.l T5_11.l.l suffix11816 = some suffix11830 := by decide +kernel

private theorem ok_root_8_2_11_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.r.l T5_11.l.r suffix11830 = some suffix11849 := by decide +kernel

private theorem ok_root_8_2_11_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.r.r T5_11.l.l suffix11849 = some suffix11850 := by decide +kernel

private theorem ok_root_8_2_11_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.r.r T5_11.l.r suffix11850 = some suffix11851 := by decide +kernel

private theorem ok_root_8_2_11_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.r.l T5_11.l.l suffix11851 = some suffix11881 := by decide +kernel

private theorem ok_root_8_2_11_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.r.l T5_11.l.r suffix11881 = some suffix11914 := by decide +kernel

private theorem ok_root_8_2_11_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.r.r T5_11.l.l suffix11914 = some suffix11915 := by decide +kernel

private theorem ok_root_8_2_11_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.r.r T5_11.l.r suffix11915 = some suffix11933 := by decide +kernel

private theorem ok_root_8_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.r T4_2.r T5_11.l suffix11479 = some suffix11933 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_8.r T4_2.r T5_11.l suffix11480 = some suffix11933
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11683)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11600)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11508)
            · exact ok_root_8_2_11_b30_b0
            · exact ok_root_8_2_11_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11531)
            · exact ok_root_8_2_11_b30_b2
            · exact ok_root_8_2_11_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11565)
            · exact ok_root_8_2_11_b30_b4
            · exact ok_root_8_2_11_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11599)
            · exact ok_root_8_2_11_b30_b6
            · exact ok_root_8_2_11_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11601)
            · exact ok_root_8_2_11_b30_b8
            · exact ok_root_8_2_11_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11618)
            · exact ok_root_8_2_11_b30_b10
            · exact ok_root_8_2_11_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11648)
            · exact ok_root_8_2_11_b30_b12
            · exact ok_root_8_2_11_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11682)
            · exact ok_root_8_2_11_b30_b14
            · exact ok_root_8_2_11_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11816)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11732)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11711)
            · exact ok_root_8_2_11_b30_b16
            · exact ok_root_8_2_11_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11731)
            · exact ok_root_8_2_11_b30_b18
            · exact ok_root_8_2_11_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11765)
            · exact ok_root_8_2_11_b30_b20
            · exact ok_root_8_2_11_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11799)
            · exact ok_root_8_2_11_b30_b22
            · exact ok_root_8_2_11_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11830)
            · exact ok_root_8_2_11_b30_b24
            · exact ok_root_8_2_11_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11850)
            · exact ok_root_8_2_11_b30_b26
            · exact ok_root_8_2_11_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11881)
            · exact ok_root_8_2_11_b30_b28
            · exact ok_root_8_2_11_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11915)
            · exact ok_root_8_2_11_b30_b30
            · exact ok_root_8_2_11_b30_b31

private theorem ok_root_8_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.r T4_2.r T5_11.r suffix11933 = some suffix12050 := by decide +kernel

private theorem ok_root_8_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add T4_2.v).add T5_11.v) T1_6 T2_9 T3_8 T4_2 T5_11 suffix7729 = some suffix12050 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_8 T4_2 T5_11 suffix7730 = some suffix12050
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9024)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8115)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7780)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7778)
            · exact ok_root_8_2_11_b0
            · exact ok_root_8_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7780)
            · exact ok_root_8_2_11_b2
            · exact ok_root_8_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8106)
            · exact ok_root_8_2_11_b4
            · exact ok_root_8_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8114)
            · exact ok_root_8_2_11_b6
            · exact ok_root_8_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
            · exact ok_root_8_2_11_b8
            · exact ok_root_8_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8245)
            · exact ok_root_8_2_11_b10
            · exact ok_root_8_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8869)
            · exact ok_root_8_2_11_b12
            · exact ok_root_8_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9020)
            · exact ok_root_8_2_11_b14
            · exact ok_root_8_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9104)
            · exact ok_root_8_2_11_b16
            · exact ok_root_8_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9109)
            · exact ok_root_8_2_11_b18
            · exact ok_root_8_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9689)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9681)
            · exact ok_root_8_2_11_b20
            · exact ok_root_8_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9843)
            · exact ok_root_8_2_11_b22
            · exact ok_root_8_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10033)
            · exact ok_root_8_2_11_b24
            · exact ok_root_8_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10046)
            · exact ok_root_8_2_11_b26
            · exact ok_root_8_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11087)
            · exact ok_root_8_2_11_b28
            · exact ok_root_8_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11933)
            · exact ok_root_8_2_11_b30
            · exact ok_root_8_2_11_b31

private theorem ok_root_8_2 : run_root_8 T4_2 suffix6054 = some suffix12050 := by
  have h12 : allH [] run_root_8_2 suffix12050 = some suffix12050 := rfl
  have h11 := prepend (f := run_root_8_2) ok_root_8_2_11 h12
  have h10 := prepend (f := run_root_8_2) ok_root_8_2_10 h11
  have h9 := prepend (f := run_root_8_2) ok_root_8_2_9 h10
  have h8 := prepend (f := run_root_8_2) ok_root_8_2_8 h9
  have h7 := prepend (f := run_root_8_2) ok_root_8_2_7 h8
  have h6 := prepend (f := run_root_8_2) ok_root_8_2_6 h7
  have h5 := prepend (f := run_root_8_2) ok_root_8_2_5 h6
  have h4 := prepend (f := run_root_8_2) ok_root_8_2_4 h5
  have h3 := prepend (f := run_root_8_2) ok_root_8_2_3 h4
  have h2 := prepend (f := run_root_8_2) ok_root_8_2_2 h3
  have h1 := prepend (f := run_root_8_2) ok_root_8_2_1 h2
  have h0 := prepend (f := run_root_8_2) ok_root_8_2_0 h1
  exact h0

private theorem ok_root_8_3 : run_root_8 T4_3 suffix12050 = some suffix12060 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix12060 = some suffix12064 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix12064 = some suffix12067 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix12067 = some suffix12068 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix12068 = some suffix12079 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix12079 = some suffix12109 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix12109 = some suffix12110 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix12110 = some suffix12110 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix12110 = some suffix12110 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix3245 = some suffix12110 := by
  have h12 : allH [] run_root_8 suffix12110 = some suffix12110 := rfl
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

private noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_9.v).add T3_9.v).add v.v) T1_6 T2_9 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix12110 = some suffix12110 := by decide +kernel

private noncomputable def run_root_9_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_9.v).add T4_1.v).add v.v) T1_6 T2_9 T3_9 T4_1 v

private theorem ok_root_9_1_0 : run_root_9_1 T5_0 suffix12110 = some suffix12113 := by decide +kernel

private theorem ok_root_9_1_1 : run_root_9_1 T5_1 suffix12113 = some suffix12114 := by decide +kernel

private theorem ok_root_9_1_2 : run_root_9_1 T5_2 suffix12114 = some suffix12114 := by decide +kernel

private theorem ok_root_9_1_3 : run_root_9_1 T5_3 suffix12114 = some suffix12114 := by decide +kernel

private theorem ok_root_9_1_4 : run_root_9_1 T5_4 suffix12114 = some suffix12114 := by decide +kernel

private theorem ok_root_9_1_5 : run_root_9_1 T5_5 suffix12114 = some suffix12114 := by decide +kernel

private theorem ok_root_9_1_6 : run_root_9_1 T5_6 suffix12114 = some suffix12114 := by decide +kernel

private theorem ok_root_9_1_7 : run_root_9_1 T5_7 suffix12114 = some suffix12114 := by decide +kernel

private theorem ok_root_9_1_8 : run_root_9_1 T5_8 suffix12114 = some suffix12114 := by decide +kernel

private theorem ok_root_9_1_9 : run_root_9_1 T5_9 suffix12114 = some suffix12114 := by decide +kernel

private theorem ok_root_9_1_10 : run_root_9_1 T5_10 suffix12114 = some suffix12193 := by decide +kernel

private theorem ok_root_9_1_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.l T4_1.l T5_11.l suffix12194 = some suffix12194 := by decide +kernel

private theorem ok_root_9_1_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.l T4_1.l T5_11.r suffix12194 = some suffix12194 := by decide +kernel

private theorem ok_root_9_1_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.l T4_1.r T5_11.l suffix12194 = some suffix12246 := by decide +kernel

private theorem ok_root_9_1_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.l T4_1.r T5_11.r suffix12246 = some suffix12248 := by decide +kernel

private theorem ok_root_9_1_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.r T4_1.l T5_11.l suffix12248 = some suffix12248 := by decide +kernel

private theorem ok_root_9_1_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.r T4_1.l T5_11.r suffix12248 = some suffix12248 := by decide +kernel

private theorem ok_root_9_1_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.r T4_1.r T5_11.l suffix12248 = some suffix12248 := by decide +kernel

private theorem ok_root_9_1_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.r T4_1.r T5_11.r suffix12248 = some suffix12248 := by decide +kernel

private theorem ok_root_9_1_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.l T4_1.l T5_11.l suffix12248 = some suffix12249 := by decide +kernel

private theorem ok_root_9_1_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.l T4_1.l T5_11.r suffix12249 = some suffix12249 := by decide +kernel

private theorem ok_root_9_1_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.l T4_1.r T5_11.l suffix12249 = some suffix12400 := by decide +kernel

private theorem ok_root_9_1_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.l T4_1.r T5_11.r suffix12400 = some suffix12414 := by decide +kernel

private theorem ok_root_9_1_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.r T4_1.l T5_11.l suffix12414 = some suffix12414 := by decide +kernel

private theorem ok_root_9_1_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.r T4_1.l T5_11.r suffix12414 = some suffix12414 := by decide +kernel

private theorem ok_root_9_1_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.r T4_1.r T5_11.l suffix12414 = some suffix12415 := by decide +kernel

private theorem ok_root_9_1_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.r T4_1.r T5_11.r suffix12415 = some suffix12416 := by decide +kernel

private theorem ok_root_9_1_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_9.l T4_1.l T5_11.l suffix12416 = some suffix12416 := by decide +kernel

private theorem ok_root_9_1_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_9.l T4_1.l T5_11.r suffix12416 = some suffix12416 := by decide +kernel

private theorem ok_root_9_1_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_9.l T4_1.r T5_11.l suffix12416 = some suffix12466 := by decide +kernel

private theorem ok_root_9_1_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_9.l T4_1.r T5_11.r suffix12466 = some suffix12468 := by decide +kernel

private theorem ok_root_9_1_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_9.r T4_1.l T5_11.l suffix12468 = some suffix12468 := by decide +kernel

private theorem ok_root_9_1_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_9.r T4_1.l T5_11.r suffix12468 = some suffix12468 := by decide +kernel

private theorem ok_root_9_1_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_9.r T4_1.r T5_11.l suffix12468 = some suffix12469 := by decide +kernel

private theorem ok_root_9_1_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_9.r T4_1.r T5_11.r suffix12469 = some suffix12469 := by decide +kernel

private theorem ok_root_9_1_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_9.l T4_1.l T5_11.l suffix12469 = some suffix12469 := by decide +kernel

private theorem ok_root_9_1_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_9.l T4_1.l T5_11.r suffix12469 = some suffix12469 := by decide +kernel

private theorem ok_root_9_1_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.r T3_9.l T4_1.r T5_11.l suffix12469 = some suffix12635 := by decide +kernel

private theorem ok_root_9_1_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.r T3_9.l T4_1.r T5_11.r suffix12635 = some suffix12650 := by decide +kernel

private theorem ok_root_9_1_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_9.r T4_1.l T5_11.l suffix12650 = some suffix12650 := by decide +kernel

private theorem ok_root_9_1_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_9.r T4_1.l T5_11.r suffix12650 = some suffix12650 := by decide +kernel

private theorem ok_root_9_1_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.r T3_9.r T4_1.r T5_11.l suffix12650 = some suffix12654 := by decide +kernel

private theorem ok_root_9_1_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.r T3_9.r T4_1.r T5_11.r suffix12654 = some suffix12657 := by decide +kernel

private theorem ok_root_9_1_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_9.v).add T4_1.v).add T5_11.v) T1_6 T2_9 T3_9 T4_1 T5_11 suffix12193 = some suffix12657 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_9 T4_1 T5_11 suffix12194 = some suffix12657
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12416)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12248)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12248)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12194)
            · exact ok_root_9_1_11_b0
            · exact ok_root_9_1_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12246)
            · exact ok_root_9_1_11_b2
            · exact ok_root_9_1_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12248)
            · exact ok_root_9_1_11_b4
            · exact ok_root_9_1_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12248)
            · exact ok_root_9_1_11_b6
            · exact ok_root_9_1_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12249)
            · exact ok_root_9_1_11_b8
            · exact ok_root_9_1_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12400)
            · exact ok_root_9_1_11_b10
            · exact ok_root_9_1_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12414)
            · exact ok_root_9_1_11_b12
            · exact ok_root_9_1_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12415)
            · exact ok_root_9_1_11_b14
            · exact ok_root_9_1_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12469)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12416)
            · exact ok_root_9_1_11_b16
            · exact ok_root_9_1_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
            · exact ok_root_9_1_11_b18
            · exact ok_root_9_1_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12468)
            · exact ok_root_9_1_11_b20
            · exact ok_root_9_1_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12469)
            · exact ok_root_9_1_11_b22
            · exact ok_root_9_1_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12469)
            · exact ok_root_9_1_11_b24
            · exact ok_root_9_1_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12635)
            · exact ok_root_9_1_11_b26
            · exact ok_root_9_1_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12650)
            · exact ok_root_9_1_11_b28
            · exact ok_root_9_1_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12654)
            · exact ok_root_9_1_11_b30
            · exact ok_root_9_1_11_b31

private theorem ok_root_9_1 : run_root_9 T4_1 suffix12110 = some suffix12657 := by
  have h12 : allH [] run_root_9_1 suffix12657 = some suffix12657 := rfl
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

private noncomputable def run_root_9_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_9.v).add T4_2.v).add v.v) T1_6 T2_9 T3_9 T4_2 v

private theorem ok_root_9_2_0 : run_root_9_2 T5_0 suffix12657 = some suffix12678 := by decide +kernel

private theorem ok_root_9_2_1 : run_root_9_2 T5_1 suffix12678 = some suffix12679 := by decide +kernel

private theorem ok_root_9_2_2 : run_root_9_2 T5_2 suffix12679 = some suffix12679 := by decide +kernel

private theorem ok_root_9_2_3 : run_root_9_2 T5_3 suffix12679 = some suffix12679 := by decide +kernel

private theorem ok_root_9_2_4 : run_root_9_2 T5_4 suffix12679 = some suffix12679 := by decide +kernel

private theorem ok_root_9_2_5 : run_root_9_2 T5_5 suffix12679 = some suffix12679 := by decide +kernel

private theorem ok_root_9_2_6 : run_root_9_2 T5_6 suffix12679 = some suffix12679 := by decide +kernel

private theorem ok_root_9_2_7 : run_root_9_2 T5_7 suffix12679 = some suffix12679 := by decide +kernel

private theorem ok_root_9_2_8 : run_root_9_2 T5_8 suffix12679 = some suffix12679 := by decide +kernel

private theorem ok_root_9_2_9 : run_root_9_2 T5_9 suffix12679 = some suffix12679 := by decide +kernel

private theorem ok_root_9_2_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_10.l.v) T1_6.l T2_9.l T3_9.l T4_2.l T5_10.l suffix12680 = some suffix12680 := by decide +kernel

private theorem ok_root_9_2_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_10.r.v) T1_6.l T2_9.l T3_9.l T4_2.l T5_10.r suffix12680 = some suffix12718 := by decide +kernel

private theorem ok_root_9_2_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.l T2_9.l T3_9.l T4_2.r T5_10.l suffix12718 = some suffix12718 := by decide +kernel

private theorem ok_root_9_2_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.l T2_9.l T3_9.l T4_2.r T5_10.r suffix12718 = some suffix12719 := by decide +kernel

private theorem ok_root_9_2_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.l T2_9.l T3_9.r T4_2.l T5_10.l suffix12719 = some suffix12719 := by decide +kernel

private theorem ok_root_9_2_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.l T2_9.l T3_9.r T4_2.l T5_10.r suffix12719 = some suffix12719 := by decide +kernel

private theorem ok_root_9_2_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.l T2_9.l T3_9.r T4_2.r T5_10.l suffix12719 = some suffix12719 := by decide +kernel

private theorem ok_root_9_2_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.l T2_9.l T3_9.r T4_2.r T5_10.r suffix12719 = some suffix12719 := by decide +kernel

private theorem ok_root_9_2_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_10.l.v) T1_6.l T2_9.r T3_9.l T4_2.l T5_10.l suffix12719 = some suffix12719 := by decide +kernel

private theorem ok_root_9_2_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_10.r.v) T1_6.l T2_9.r T3_9.l T4_2.l T5_10.r suffix12719 = some suffix12758 := by decide +kernel

private theorem ok_root_9_2_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_9.l T4_2.r T5_10.l suffix12758 = some suffix12758 := by decide +kernel

private theorem ok_root_9_2_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_9.l T4_2.r T5_10.r suffix12758 = some suffix12759 := by decide +kernel

private theorem ok_root_9_2_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.l T2_9.r T3_9.r T4_2.l T5_10.l suffix12759 = some suffix12759 := by decide +kernel

private theorem ok_root_9_2_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.l T2_9.r T3_9.r T4_2.l T5_10.r suffix12759 = some suffix12759 := by decide +kernel

private theorem ok_root_9_2_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_9.r T4_2.r T5_10.l suffix12759 = some suffix12759 := by decide +kernel

private theorem ok_root_9_2_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_9.r T4_2.r T5_10.r suffix12759 = some suffix12759 := by decide +kernel

private theorem ok_root_9_2_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_9.l T4_2.l T5_10.l suffix12759 = some suffix12760 := by decide +kernel

private theorem ok_root_9_2_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_9.l T4_2.l T5_10.r suffix12760 = some suffix12906 := by decide +kernel

private theorem ok_root_9_2_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_9.l T4_2.r T5_10.l suffix12906 = some suffix12906 := by decide +kernel

private theorem ok_root_9_2_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_9.l T4_2.r T5_10.r suffix12906 = some suffix12919 := by decide +kernel

private theorem ok_root_9_2_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_9.r T4_2.l T5_10.l suffix12919 = some suffix12919 := by decide +kernel

private theorem ok_root_9_2_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_9.r T4_2.l T5_10.r suffix12919 = some suffix12920 := by decide +kernel

private theorem ok_root_9_2_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_9.r T4_2.r T5_10.l suffix12920 = some suffix12920 := by decide +kernel

private theorem ok_root_9_2_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_9.r T4_2.r T5_10.r suffix12920 = some suffix12920 := by decide +kernel

private theorem ok_root_9_2_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_9.l T4_2.l T5_10.l suffix12920 = some suffix12920 := by decide +kernel

private theorem ok_root_9_2_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_9.l T4_2.l T5_10.r suffix12920 = some suffix13076 := by decide +kernel

private theorem ok_root_9_2_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_9.l T4_2.r T5_10.l suffix13076 = some suffix13076 := by decide +kernel

private theorem ok_root_9_2_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_9.l T4_2.r T5_10.r suffix13076 = some suffix13108 := by decide +kernel

private theorem ok_root_9_2_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_9.r T4_2.l T5_10.l suffix13108 = some suffix13108 := by decide +kernel

private theorem ok_root_9_2_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_9.r T4_2.l T5_10.r suffix13108 = some suffix13110 := by decide +kernel

private theorem ok_root_9_2_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_9.r T4_2.r T5_10.l suffix13110 = some suffix13110 := by decide +kernel

private theorem ok_root_9_2_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_9.r T4_2.r T5_10.r suffix13110 = some suffix13111 := by decide +kernel

private theorem ok_root_9_2_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_9.v).add T4_2.v).add T5_10.v) T1_6 T2_9 T3_9 T4_2 T5_10 suffix12679 = some suffix13111 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_9 T4_2 T5_10 suffix12680 = some suffix13111
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12759)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12680)
            · exact ok_root_9_2_10_b0
            · exact ok_root_9_2_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12718)
            · exact ok_root_9_2_10_b2
            · exact ok_root_9_2_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
            · exact ok_root_9_2_10_b4
            · exact ok_root_9_2_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
            · exact ok_root_9_2_10_b6
            · exact ok_root_9_2_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
            · exact ok_root_9_2_10_b8
            · exact ok_root_9_2_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12758)
            · exact ok_root_9_2_10_b10
            · exact ok_root_9_2_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12759)
            · exact ok_root_9_2_10_b12
            · exact ok_root_9_2_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12759)
            · exact ok_root_9_2_10_b14
            · exact ok_root_9_2_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12920)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12919)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12760)
            · exact ok_root_9_2_10_b16
            · exact ok_root_9_2_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12906)
            · exact ok_root_9_2_10_b18
            · exact ok_root_9_2_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12919)
            · exact ok_root_9_2_10_b20
            · exact ok_root_9_2_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12920)
            · exact ok_root_9_2_10_b22
            · exact ok_root_9_2_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12920)
            · exact ok_root_9_2_10_b24
            · exact ok_root_9_2_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13076)
            · exact ok_root_9_2_10_b26
            · exact ok_root_9_2_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13108)
            · exact ok_root_9_2_10_b28
            · exact ok_root_9_2_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13110)
            · exact ok_root_9_2_10_b30
            · exact ok_root_9_2_10_b31

private theorem ok_root_9_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.l T4_2.l T5_11.l suffix13112 = some suffix13229 := by decide +kernel

private theorem ok_root_9_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.l T4_2.l T5_11.r suffix13229 = some suffix13233 := by decide +kernel

private theorem ok_root_9_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.l T4_2.r T5_11.l suffix13233 = some suffix13236 := by decide +kernel

private theorem ok_root_9_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.l T4_2.r T5_11.r suffix13236 = some suffix13237 := by decide +kernel

private theorem ok_root_9_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.r T4_2.l T5_11.l suffix13237 = some suffix13238 := by decide +kernel

private theorem ok_root_9_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.r T4_2.l T5_11.r suffix13238 = some suffix13238 := by decide +kernel

private theorem ok_root_9_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.r T4_2.r T5_11.l suffix13238 = some suffix13238 := by decide +kernel

private theorem ok_root_9_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.r T4_2.r T5_11.r suffix13238 = some suffix13238 := by decide +kernel

private theorem ok_root_9_2_11_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l suffix13239 = some suffix13253 := by decide +kernel

private theorem ok_root_9_2_11_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r suffix13253 = some suffix13254 := by decide +kernel

private theorem ok_root_9_2_11_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l suffix13254 = some suffix13255 := by decide +kernel

private theorem ok_root_9_2_11_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r suffix13255 = some suffix13256 := by decide +kernel

private theorem ok_root_9_2_11_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l suffix13256 = some suffix13257 := by decide +kernel

private theorem ok_root_9_2_11_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r suffix13257 = some suffix13258 := by decide +kernel

private theorem ok_root_9_2_11_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l suffix13258 = some suffix13258 := by decide +kernel

private theorem ok_root_9_2_11_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r suffix13258 = some suffix13258 := by decide +kernel

private theorem ok_root_9_2_11_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l suffix13258 = some suffix13259 := by decide +kernel

private theorem ok_root_9_2_11_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r suffix13259 = some suffix13260 := by decide +kernel

private theorem ok_root_9_2_11_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l suffix13260 = some suffix13261 := by decide +kernel

private theorem ok_root_9_2_11_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r suffix13261 = some suffix13262 := by decide +kernel

private theorem ok_root_9_2_11_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l suffix13262 = some suffix13262 := by decide +kernel

private theorem ok_root_9_2_11_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r suffix13262 = some suffix13263 := by decide +kernel

private theorem ok_root_9_2_11_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l suffix13263 = some suffix13263 := by decide +kernel

private theorem ok_root_9_2_11_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r suffix13263 = some suffix13263 := by decide +kernel

private theorem ok_root_9_2_11_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l suffix13263 = some suffix13296 := by decide +kernel

private theorem ok_root_9_2_11_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r suffix13296 = some suffix13329 := by decide +kernel

private theorem ok_root_9_2_11_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l suffix13329 = some suffix13360 := by decide +kernel

private theorem ok_root_9_2_11_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r suffix13360 = some suffix13393 := by decide +kernel

private theorem ok_root_9_2_11_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l suffix13393 = some suffix13409 := by decide +kernel

private theorem ok_root_9_2_11_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r suffix13409 = some suffix13432 := by decide +kernel

private theorem ok_root_9_2_11_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l suffix13432 = some suffix13442 := by decide +kernel

private theorem ok_root_9_2_11_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r suffix13442 = some suffix13460 := by decide +kernel

private theorem ok_root_9_2_11_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l suffix13460 = some suffix13485 := by decide +kernel

private theorem ok_root_9_2_11_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r suffix13485 = some suffix13518 := by decide +kernel

private theorem ok_root_9_2_11_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l suffix13518 = some suffix13545 := by decide +kernel

private theorem ok_root_9_2_11_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r suffix13545 = some suffix13578 := by decide +kernel

private theorem ok_root_9_2_11_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l suffix13578 = some suffix13585 := by decide +kernel

private theorem ok_root_9_2_11_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r suffix13585 = some suffix13607 := by decide +kernel

private theorem ok_root_9_2_11_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l suffix13607 = some suffix13608 := by decide +kernel

private theorem ok_root_9_2_11_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r suffix13608 = some suffix13630 := by decide +kernel

private theorem ok_root_9_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.l T4_2.l T5_11.l suffix13238 = some suffix13630 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_9.r T3_9.l T4_2.l T5_11.l suffix13239 = some suffix13630
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13263)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13258)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
            · exact ok_root_9_2_11_b8_b0
            · exact ok_root_9_2_11_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13255)
            · exact ok_root_9_2_11_b8_b2
            · exact ok_root_9_2_11_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13257)
            · exact ok_root_9_2_11_b8_b4
            · exact ok_root_9_2_11_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13258)
            · exact ok_root_9_2_11_b8_b6
            · exact ok_root_9_2_11_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13262)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13259)
            · exact ok_root_9_2_11_b8_b8
            · exact ok_root_9_2_11_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13261)
            · exact ok_root_9_2_11_b8_b10
            · exact ok_root_9_2_11_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13262)
            · exact ok_root_9_2_11_b8_b12
            · exact ok_root_9_2_11_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13263)
            · exact ok_root_9_2_11_b8_b14
            · exact ok_root_9_2_11_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13460)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13393)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13296)
            · exact ok_root_9_2_11_b8_b16
            · exact ok_root_9_2_11_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13360)
            · exact ok_root_9_2_11_b8_b18
            · exact ok_root_9_2_11_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13409)
            · exact ok_root_9_2_11_b8_b20
            · exact ok_root_9_2_11_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13442)
            · exact ok_root_9_2_11_b8_b22
            · exact ok_root_9_2_11_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13485)
            · exact ok_root_9_2_11_b8_b24
            · exact ok_root_9_2_11_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13545)
            · exact ok_root_9_2_11_b8_b26
            · exact ok_root_9_2_11_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13585)
            · exact ok_root_9_2_11_b8_b28
            · exact ok_root_9_2_11_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13608)
            · exact ok_root_9_2_11_b8_b30
            · exact ok_root_9_2_11_b8_b31

private theorem ok_root_9_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.l T4_2.l T5_11.r suffix13630 = some suffix13772 := by decide +kernel

private theorem ok_root_9_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.l T4_2.r T5_11.l suffix13772 = some suffix13780 := by decide +kernel

private theorem ok_root_9_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.l T4_2.r T5_11.r suffix13780 = some suffix13781 := by decide +kernel

private theorem ok_root_9_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.r T4_2.l T5_11.l suffix13781 = some suffix13786 := by decide +kernel

private theorem ok_root_9_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.r T4_2.l T5_11.r suffix13786 = some suffix13792 := by decide +kernel

private theorem ok_root_9_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.r T4_2.r T5_11.l suffix13792 = some suffix13793 := by decide +kernel

private theorem ok_root_9_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.r T4_2.r T5_11.r suffix13793 = some suffix13794 := by decide +kernel

private theorem ok_root_9_2_11_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_9.l.l T4_2.l.l T5_11.l.l suffix13795 = some suffix13813 := by decide +kernel

private theorem ok_root_9_2_11_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_9.l.l T4_2.l.l T5_11.l.r suffix13813 = some suffix13814 := by decide +kernel

private theorem ok_root_9_2_11_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_9.l.l T4_2.l.r T5_11.l.l suffix13814 = some suffix13831 := by decide +kernel

private theorem ok_root_9_2_11_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_9.l.l T4_2.l.r T5_11.l.r suffix13831 = some suffix13832 := by decide +kernel

private theorem ok_root_9_2_11_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_9.l.r T4_2.l.l T5_11.l.l suffix13832 = some suffix13833 := by decide +kernel

private theorem ok_root_9_2_11_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_9.l.r T4_2.l.l T5_11.l.r suffix13833 = some suffix13834 := by decide +kernel

private theorem ok_root_9_2_11_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_9.l.r T4_2.l.r T5_11.l.l suffix13834 = some suffix13835 := by decide +kernel

private theorem ok_root_9_2_11_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_9.l.r T4_2.l.r T5_11.l.r suffix13835 = some suffix13836 := by decide +kernel

private theorem ok_root_9_2_11_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.r T3_9.l.l T4_2.l.l T5_11.l.l suffix13836 = some suffix13869 := by decide +kernel

private theorem ok_root_9_2_11_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.r T3_9.l.l T4_2.l.l T5_11.l.r suffix13869 = some suffix13902 := by decide +kernel

private theorem ok_root_9_2_11_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.r T3_9.l.l T4_2.l.r T5_11.l.l suffix13902 = some suffix13935 := by decide +kernel

private theorem ok_root_9_2_11_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.r T3_9.l.l T4_2.l.r T5_11.l.r suffix13935 = some suffix13968 := by decide +kernel

private theorem ok_root_9_2_11_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.r T3_9.l.r T4_2.l.l T5_11.l.l suffix13968 = some suffix13987 := by decide +kernel

private theorem ok_root_9_2_11_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.r T3_9.l.r T4_2.l.l T5_11.l.r suffix13987 = some suffix14004 := by decide +kernel

private theorem ok_root_9_2_11_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.r T3_9.l.r T4_2.l.r T5_11.l.l suffix14004 = some suffix14023 := by decide +kernel

private theorem ok_root_9_2_11_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.r T3_9.l.r T4_2.l.r T5_11.l.r suffix14023 = some suffix14045 := by decide +kernel

private theorem ok_root_9_2_11_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.l T3_9.l.l T4_2.l.l T5_11.l.l suffix14045 = some suffix14046 := by decide +kernel

private theorem ok_root_9_2_11_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.l T3_9.l.l T4_2.l.l T5_11.l.r suffix14046 = some suffix14047 := by decide +kernel

private theorem ok_root_9_2_11_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.l T3_9.l.l T4_2.l.r T5_11.l.l suffix14047 = some suffix14048 := by decide +kernel

private theorem ok_root_9_2_11_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.l T3_9.l.l T4_2.l.r T5_11.l.r suffix14048 = some suffix14049 := by decide +kernel

private theorem ok_root_9_2_11_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.l T3_9.l.r T4_2.l.l T5_11.l.l suffix14049 = some suffix14050 := by decide +kernel

private theorem ok_root_9_2_11_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.l T3_9.l.r T4_2.l.l T5_11.l.r suffix14050 = some suffix14050 := by decide +kernel

private theorem ok_root_9_2_11_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.l T3_9.l.r T4_2.l.r T5_11.l.l suffix14050 = some suffix14051 := by decide +kernel

private theorem ok_root_9_2_11_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.l T3_9.l.r T4_2.l.r T5_11.l.r suffix14051 = some suffix14052 := by decide +kernel

private theorem ok_root_9_2_11_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.r T3_9.l.l T4_2.l.l T5_11.l.l suffix14052 = some suffix14082 := by decide +kernel

private theorem ok_root_9_2_11_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.r T3_9.l.l T4_2.l.l T5_11.l.r suffix14082 = some suffix14111 := by decide +kernel

private theorem ok_root_9_2_11_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.r T3_9.l.l T4_2.l.r T5_11.l.l suffix14111 = some suffix14144 := by decide +kernel

private theorem ok_root_9_2_11_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.r T3_9.l.l T4_2.l.r T5_11.l.r suffix14144 = some suffix14177 := by decide +kernel

private theorem ok_root_9_2_11_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.r T3_9.l.r T4_2.l.l T5_11.l.l suffix14177 = some suffix14191 := by decide +kernel

private theorem ok_root_9_2_11_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.r T3_9.l.r T4_2.l.l T5_11.l.r suffix14191 = some suffix14192 := by decide +kernel

private theorem ok_root_9_2_11_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.r T3_9.l.r T4_2.l.r T5_11.l.l suffix14192 = some suffix14220 := by decide +kernel

private theorem ok_root_9_2_11_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.r T3_9.l.r T4_2.l.r T5_11.l.r suffix14220 = some suffix14248 := by decide +kernel

private theorem ok_root_9_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_9.l T4_2.l T5_11.l suffix13794 = some suffix14248 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.l T3_9.l T4_2.l T5_11.l suffix13795 = some suffix14248
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14045)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13836)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13813)
            · exact ok_root_9_2_11_b16_b0
            · exact ok_root_9_2_11_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13831)
            · exact ok_root_9_2_11_b16_b2
            · exact ok_root_9_2_11_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13833)
            · exact ok_root_9_2_11_b16_b4
            · exact ok_root_9_2_11_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13835)
            · exact ok_root_9_2_11_b16_b6
            · exact ok_root_9_2_11_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13968)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13869)
            · exact ok_root_9_2_11_b16_b8
            · exact ok_root_9_2_11_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13935)
            · exact ok_root_9_2_11_b16_b10
            · exact ok_root_9_2_11_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13987)
            · exact ok_root_9_2_11_b16_b12
            · exact ok_root_9_2_11_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14023)
            · exact ok_root_9_2_11_b16_b14
            · exact ok_root_9_2_11_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14052)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14049)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14046)
            · exact ok_root_9_2_11_b16_b16
            · exact ok_root_9_2_11_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14048)
            · exact ok_root_9_2_11_b16_b18
            · exact ok_root_9_2_11_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14050)
            · exact ok_root_9_2_11_b16_b20
            · exact ok_root_9_2_11_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14051)
            · exact ok_root_9_2_11_b16_b22
            · exact ok_root_9_2_11_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14177)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14082)
            · exact ok_root_9_2_11_b16_b24
            · exact ok_root_9_2_11_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14144)
            · exact ok_root_9_2_11_b16_b26
            · exact ok_root_9_2_11_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14191)
            · exact ok_root_9_2_11_b16_b28
            · exact ok_root_9_2_11_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14220)
            · exact ok_root_9_2_11_b16_b30
            · exact ok_root_9_2_11_b16_b31

private theorem ok_root_9_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_9.l T4_2.l T5_11.r suffix14248 = some suffix14257 := by decide +kernel

private theorem ok_root_9_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_9.l T4_2.r T5_11.l suffix14257 = some suffix14411 := by decide +kernel

private theorem ok_root_9_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_9.l T4_2.r T5_11.r suffix14411 = some suffix14418 := by decide +kernel

private theorem ok_root_9_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_9.r T4_2.l T5_11.l suffix14418 = some suffix14426 := by decide +kernel

private theorem ok_root_9_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_9.r T4_2.l T5_11.r suffix14426 = some suffix14428 := by decide +kernel

private theorem ok_root_9_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_9.r T4_2.r T5_11.l suffix14428 = some suffix14432 := by decide +kernel

private theorem ok_root_9_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_9.r T4_2.r T5_11.r suffix14432 = some suffix14433 := by decide +kernel

private theorem ok_root_9_2_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l suffix14434 = some suffix14467 := by decide +kernel

private theorem ok_root_9_2_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r suffix14467 = some suffix14500 := by decide +kernel

private theorem ok_root_9_2_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l suffix14500 = some suffix14533 := by decide +kernel

private theorem ok_root_9_2_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r suffix14533 = some suffix14566 := by decide +kernel

private theorem ok_root_9_2_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l suffix14566 = some suffix14598 := by decide +kernel

private theorem ok_root_9_2_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r suffix14598 = some suffix14631 := by decide +kernel

private theorem ok_root_9_2_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l suffix14631 = some suffix14662 := by decide +kernel

private theorem ok_root_9_2_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r suffix14662 = some suffix14695 := by decide +kernel

private theorem ok_root_9_2_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l suffix14695 = some suffix14728 := by decide +kernel

private theorem ok_root_9_2_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r suffix14728 = some suffix14761 := by decide +kernel

private theorem ok_root_9_2_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l suffix14761 = some suffix14794 := by decide +kernel

private theorem ok_root_9_2_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r suffix14794 = some suffix14827 := by decide +kernel

private theorem ok_root_9_2_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l suffix14827 = some suffix14854 := by decide +kernel

private theorem ok_root_9_2_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r suffix14854 = some suffix14887 := by decide +kernel

private theorem ok_root_9_2_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l suffix14887 = some suffix14917 := by decide +kernel

private theorem ok_root_9_2_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r suffix14917 = some suffix14950 := by decide +kernel

private theorem ok_root_9_2_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l suffix14950 = some suffix14983 := by decide +kernel

private theorem ok_root_9_2_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r suffix14983 = some suffix15016 := by decide +kernel

private theorem ok_root_9_2_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l suffix15016 = some suffix15049 := by decide +kernel

private theorem ok_root_9_2_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r suffix15049 = some suffix15082 := by decide +kernel

private theorem ok_root_9_2_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l suffix15082 = some suffix15113 := by decide +kernel

private theorem ok_root_9_2_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r suffix15113 = some suffix15146 := by decide +kernel

private theorem ok_root_9_2_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l suffix15146 = some suffix15179 := by decide +kernel

private theorem ok_root_9_2_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r suffix15179 = some suffix15212 := by decide +kernel

private theorem ok_root_9_2_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l suffix15212 = some suffix15245 := by decide +kernel

private theorem ok_root_9_2_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r suffix15245 = some suffix15278 := by decide +kernel

private theorem ok_root_9_2_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l suffix15278 = some suffix15311 := by decide +kernel

private theorem ok_root_9_2_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r suffix15311 = some suffix15344 := by decide +kernel

private theorem ok_root_9_2_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l suffix15344 = some suffix15374 := by decide +kernel

private theorem ok_root_9_2_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r suffix15374 = some suffix15407 := by decide +kernel

private theorem ok_root_9_2_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l suffix15407 = some suffix15440 := by decide +kernel

private theorem ok_root_9_2_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r suffix15440 = some suffix15473 := by decide +kernel

private theorem ok_root_9_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_9.l T4_2.l T5_11.l suffix14433 = some suffix15473 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_9.l T4_2.l T5_11.l suffix14434 = some suffix15473
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14950)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14695)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14566)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14467)
            · exact ok_root_9_2_11_b24_b0
            · exact ok_root_9_2_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14533)
            · exact ok_root_9_2_11_b24_b2
            · exact ok_root_9_2_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14598)
            · exact ok_root_9_2_11_b24_b4
            · exact ok_root_9_2_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14662)
            · exact ok_root_9_2_11_b24_b6
            · exact ok_root_9_2_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14827)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14728)
            · exact ok_root_9_2_11_b24_b8
            · exact ok_root_9_2_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14794)
            · exact ok_root_9_2_11_b24_b10
            · exact ok_root_9_2_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14854)
            · exact ok_root_9_2_11_b24_b12
            · exact ok_root_9_2_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14917)
            · exact ok_root_9_2_11_b24_b14
            · exact ok_root_9_2_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15212)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14983)
            · exact ok_root_9_2_11_b24_b16
            · exact ok_root_9_2_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15049)
            · exact ok_root_9_2_11_b24_b18
            · exact ok_root_9_2_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15113)
            · exact ok_root_9_2_11_b24_b20
            · exact ok_root_9_2_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15179)
            · exact ok_root_9_2_11_b24_b22
            · exact ok_root_9_2_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15245)
            · exact ok_root_9_2_11_b24_b24
            · exact ok_root_9_2_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15311)
            · exact ok_root_9_2_11_b24_b26
            · exact ok_root_9_2_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15374)
            · exact ok_root_9_2_11_b24_b28
            · exact ok_root_9_2_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15440)
            · exact ok_root_9_2_11_b24_b30
            · exact ok_root_9_2_11_b24_b31

private theorem ok_root_9_2_11_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.r.l suffix15474 = some suffix15507 := by decide +kernel

private theorem ok_root_9_2_11_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.r.r suffix15507 = some suffix15508 := by decide +kernel

private theorem ok_root_9_2_11_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.r.l suffix15508 = some suffix15541 := by decide +kernel

private theorem ok_root_9_2_11_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.r.r suffix15541 = some suffix15542 := by decide +kernel

private theorem ok_root_9_2_11_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.r.l suffix15542 = some suffix15571 := by decide +kernel

private theorem ok_root_9_2_11_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.r.r suffix15571 = some suffix15572 := by decide +kernel

private theorem ok_root_9_2_11_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.r.l suffix15572 = some suffix15603 := by decide +kernel

private theorem ok_root_9_2_11_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.r.r suffix15603 = some suffix15604 := by decide +kernel

private theorem ok_root_9_2_11_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.r.l suffix15604 = some suffix15637 := by decide +kernel

private theorem ok_root_9_2_11_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.r.r suffix15637 = some suffix15638 := by decide +kernel

private theorem ok_root_9_2_11_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.r.l suffix15638 = some suffix15671 := by decide +kernel

private theorem ok_root_9_2_11_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.r.r suffix15671 = some suffix15703 := by decide +kernel

private theorem ok_root_9_2_11_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.r.l suffix15703 = some suffix15736 := by decide +kernel

private theorem ok_root_9_2_11_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.r.r suffix15736 = some suffix15737 := by decide +kernel

private theorem ok_root_9_2_11_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.r.l suffix15737 = some suffix15770 := by decide +kernel

private theorem ok_root_9_2_11_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.r.r suffix15770 = some suffix15771 := by decide +kernel

private theorem ok_root_9_2_11_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.r.l suffix15771 = some suffix15802 := by decide +kernel

private theorem ok_root_9_2_11_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.r.r suffix15802 = some suffix15803 := by decide +kernel

private theorem ok_root_9_2_11_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.r.l suffix15803 = some suffix15836 := by decide +kernel

private theorem ok_root_9_2_11_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.r.r suffix15836 = some suffix15837 := by decide +kernel

private theorem ok_root_9_2_11_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.r.l suffix15837 = some suffix15863 := by decide +kernel

private theorem ok_root_9_2_11_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.r.r suffix15863 = some suffix15864 := by decide +kernel

private theorem ok_root_9_2_11_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.r.l suffix15864 = some suffix15897 := by decide +kernel

private theorem ok_root_9_2_11_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.r.r suffix15897 = some suffix15898 := by decide +kernel

private theorem ok_root_9_2_11_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.r.l suffix15898 = some suffix15931 := by decide +kernel

private theorem ok_root_9_2_11_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.r.r suffix15931 = some suffix15932 := by decide +kernel

private theorem ok_root_9_2_11_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.r.l suffix15932 = some suffix15965 := by decide +kernel

private theorem ok_root_9_2_11_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.r.r suffix15965 = some suffix15997 := by decide +kernel

private theorem ok_root_9_2_11_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.r.l suffix15997 = some suffix16030 := by decide +kernel

private theorem ok_root_9_2_11_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.r.r suffix16030 = some suffix16031 := by decide +kernel

private theorem ok_root_9_2_11_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.r.l suffix16031 = some suffix16064 := by decide +kernel

private theorem ok_root_9_2_11_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.r.r suffix16064 = some suffix16097 := by decide +kernel

private theorem ok_root_9_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_9.l T4_2.l T5_11.r suffix15473 = some suffix16097 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_9.l T4_2.l T5_11.r suffix15474 = some suffix16097
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15771)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15604)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15542)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15507)
            · exact ok_root_9_2_11_b25_b0
            · exact ok_root_9_2_11_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15541)
            · exact ok_root_9_2_11_b25_b2
            · exact ok_root_9_2_11_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15571)
            · exact ok_root_9_2_11_b25_b4
            · exact ok_root_9_2_11_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15603)
            · exact ok_root_9_2_11_b25_b6
            · exact ok_root_9_2_11_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15637)
            · exact ok_root_9_2_11_b25_b8
            · exact ok_root_9_2_11_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15671)
            · exact ok_root_9_2_11_b25_b10
            · exact ok_root_9_2_11_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15736)
            · exact ok_root_9_2_11_b25_b12
            · exact ok_root_9_2_11_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15770)
            · exact ok_root_9_2_11_b25_b14
            · exact ok_root_9_2_11_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15898)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15837)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15802)
            · exact ok_root_9_2_11_b25_b16
            · exact ok_root_9_2_11_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15836)
            · exact ok_root_9_2_11_b25_b18
            · exact ok_root_9_2_11_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15863)
            · exact ok_root_9_2_11_b25_b20
            · exact ok_root_9_2_11_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15897)
            · exact ok_root_9_2_11_b25_b22
            · exact ok_root_9_2_11_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15931)
            · exact ok_root_9_2_11_b25_b24
            · exact ok_root_9_2_11_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15965)
            · exact ok_root_9_2_11_b25_b26
            · exact ok_root_9_2_11_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16030)
            · exact ok_root_9_2_11_b25_b28
            · exact ok_root_9_2_11_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16064)
            · exact ok_root_9_2_11_b25_b30
            · exact ok_root_9_2_11_b25_b31

private theorem ok_root_9_2_11_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.l suffix16098 = some suffix16130 := by decide +kernel

private theorem ok_root_9_2_11_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.r suffix16130 = some suffix16163 := by decide +kernel

private theorem ok_root_9_2_11_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.l suffix16163 = some suffix16164 := by decide +kernel

private theorem ok_root_9_2_11_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.r suffix16164 = some suffix16165 := by decide +kernel

private theorem ok_root_9_2_11_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.l suffix16165 = some suffix16176 := by decide +kernel

private theorem ok_root_9_2_11_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.r suffix16176 = some suffix16205 := by decide +kernel

private theorem ok_root_9_2_11_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.l suffix16205 = some suffix16206 := by decide +kernel

private theorem ok_root_9_2_11_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.r suffix16206 = some suffix16207 := by decide +kernel

private theorem ok_root_9_2_11_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.r.l T5_11.l.l suffix16207 = some suffix16237 := by decide +kernel

private theorem ok_root_9_2_11_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.r.l T5_11.l.r suffix16237 = some suffix16270 := by decide +kernel

private theorem ok_root_9_2_11_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.r.r T5_11.l.l suffix16270 = some suffix16271 := by decide +kernel

private theorem ok_root_9_2_11_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.r.r T5_11.l.r suffix16271 = some suffix16272 := by decide +kernel

private theorem ok_root_9_2_11_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.r.l T5_11.l.l suffix16272 = some suffix16288 := by decide +kernel

private theorem ok_root_9_2_11_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.r.l T5_11.l.r suffix16288 = some suffix16319 := by decide +kernel

private theorem ok_root_9_2_11_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.r.r T5_11.l.l suffix16319 = some suffix16320 := by decide +kernel

private theorem ok_root_9_2_11_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.r.r T5_11.l.r suffix16320 = some suffix16321 := by decide +kernel

private theorem ok_root_9_2_11_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.l suffix16321 = some suffix16354 := by decide +kernel

private theorem ok_root_9_2_11_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.r.l T5_11.l.r suffix16354 = some suffix16387 := by decide +kernel

private theorem ok_root_9_2_11_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.l suffix16387 = some suffix16388 := by decide +kernel

private theorem ok_root_9_2_11_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.r.r T5_11.l.r suffix16388 = some suffix16389 := by decide +kernel

private theorem ok_root_9_2_11_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.l suffix16389 = some suffix16420 := by decide +kernel

private theorem ok_root_9_2_11_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.r.l T5_11.l.r suffix16420 = some suffix16453 := by decide +kernel

private theorem ok_root_9_2_11_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.l suffix16453 = some suffix16454 := by decide +kernel

private theorem ok_root_9_2_11_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.r.r T5_11.l.r suffix16454 = some suffix16478 := by decide +kernel

private theorem ok_root_9_2_11_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.r.l T5_11.l.l suffix16478 = some suffix16511 := by decide +kernel

private theorem ok_root_9_2_11_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.r.l T5_11.l.r suffix16511 = some suffix16544 := by decide +kernel

private theorem ok_root_9_2_11_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.r.r T5_11.l.l suffix16544 = some suffix16545 := by decide +kernel

private theorem ok_root_9_2_11_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.r.r T5_11.l.r suffix16545 = some suffix16575 := by decide +kernel

private theorem ok_root_9_2_11_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.r.l T5_11.l.l suffix16575 = some suffix16607 := by decide +kernel

private theorem ok_root_9_2_11_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.r.l T5_11.l.r suffix16607 = some suffix16640 := by decide +kernel

private theorem ok_root_9_2_11_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.r.r T5_11.l.l suffix16640 = some suffix16641 := by decide +kernel

private theorem ok_root_9_2_11_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.r.r T5_11.l.r suffix16641 = some suffix16669 := by decide +kernel

private theorem ok_root_9_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_9.r T3_9.l T4_2.r T5_11.l suffix16097 = some suffix16669 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_9.l T4_2.r T5_11.l suffix16098 = some suffix16669
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16321)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16207)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16130)
            · exact ok_root_9_2_11_b26_b0
            · exact ok_root_9_2_11_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16164)
            · exact ok_root_9_2_11_b26_b2
            · exact ok_root_9_2_11_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16176)
            · exact ok_root_9_2_11_b26_b4
            · exact ok_root_9_2_11_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16206)
            · exact ok_root_9_2_11_b26_b6
            · exact ok_root_9_2_11_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16237)
            · exact ok_root_9_2_11_b26_b8
            · exact ok_root_9_2_11_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16271)
            · exact ok_root_9_2_11_b26_b10
            · exact ok_root_9_2_11_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16288)
            · exact ok_root_9_2_11_b26_b12
            · exact ok_root_9_2_11_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16320)
            · exact ok_root_9_2_11_b26_b14
            · exact ok_root_9_2_11_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16478)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16354)
            · exact ok_root_9_2_11_b26_b16
            · exact ok_root_9_2_11_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16388)
            · exact ok_root_9_2_11_b26_b18
            · exact ok_root_9_2_11_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16420)
            · exact ok_root_9_2_11_b26_b20
            · exact ok_root_9_2_11_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16454)
            · exact ok_root_9_2_11_b26_b22
            · exact ok_root_9_2_11_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16511)
            · exact ok_root_9_2_11_b26_b24
            · exact ok_root_9_2_11_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16545)
            · exact ok_root_9_2_11_b26_b26
            · exact ok_root_9_2_11_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16607)
            · exact ok_root_9_2_11_b26_b28
            · exact ok_root_9_2_11_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16641)
            · exact ok_root_9_2_11_b26_b30
            · exact ok_root_9_2_11_b26_b31

private theorem ok_root_9_2_11_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.r.l T5_11.r.l suffix16670 = some suffix16671 := by decide +kernel

private theorem ok_root_9_2_11_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.r.l T5_11.r.r suffix16671 = some suffix16672 := by decide +kernel

private theorem ok_root_9_2_11_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.r.r T5_11.r.l suffix16672 = some suffix16673 := by decide +kernel

private theorem ok_root_9_2_11_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_9.l.l T4_2.r.r T5_11.r.r suffix16673 = some suffix16673 := by decide +kernel

private theorem ok_root_9_2_11_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.r.l T5_11.r.l suffix16673 = some suffix16674 := by decide +kernel

private theorem ok_root_9_2_11_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.r.l T5_11.r.r suffix16674 = some suffix16675 := by decide +kernel

private theorem ok_root_9_2_11_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.r.r T5_11.r.l suffix16675 = some suffix16676 := by decide +kernel

private theorem ok_root_9_2_11_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_9.l.r T4_2.r.r T5_11.r.r suffix16676 = some suffix16676 := by decide +kernel

private theorem ok_root_9_2_11_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.r.l T5_11.r.l suffix16676 = some suffix16709 := by decide +kernel

private theorem ok_root_9_2_11_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.r.l T5_11.r.r suffix16709 = some suffix16710 := by decide +kernel

private theorem ok_root_9_2_11_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.r.r T5_11.r.l suffix16710 = some suffix16711 := by decide +kernel

private theorem ok_root_9_2_11_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_9.l.l T4_2.r.r T5_11.r.r suffix16711 = some suffix16712 := by decide +kernel

private theorem ok_root_9_2_11_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.r.l T5_11.r.l suffix16712 = some suffix16743 := by decide +kernel

private theorem ok_root_9_2_11_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.r.l T5_11.r.r suffix16743 = some suffix16744 := by decide +kernel

private theorem ok_root_9_2_11_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.r.r T5_11.r.l suffix16744 = some suffix16745 := by decide +kernel

private theorem ok_root_9_2_11_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_9.l.r T4_2.r.r T5_11.r.r suffix16745 = some suffix16746 := by decide +kernel

private theorem ok_root_9_2_11_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.r.l T5_11.r.l suffix16746 = some suffix16779 := by decide +kernel

private theorem ok_root_9_2_11_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.r.l T5_11.r.r suffix16779 = some suffix16780 := by decide +kernel

private theorem ok_root_9_2_11_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.r.r T5_11.r.l suffix16780 = some suffix16781 := by decide +kernel

private theorem ok_root_9_2_11_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.l T3_9.l.l T4_2.r.r T5_11.r.r suffix16781 = some suffix16782 := by decide +kernel

private theorem ok_root_9_2_11_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.r.l T5_11.r.l suffix16782 = some suffix16814 := by decide +kernel

private theorem ok_root_9_2_11_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.r.l T5_11.r.r suffix16814 = some suffix16815 := by decide +kernel

private theorem ok_root_9_2_11_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.r.r T5_11.r.l suffix16815 = some suffix16816 := by decide +kernel

private theorem ok_root_9_2_11_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.l T3_9.l.r T4_2.r.r T5_11.r.r suffix16816 = some suffix16817 := by decide +kernel

private theorem ok_root_9_2_11_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.r.l T5_11.r.l suffix16817 = some suffix16850 := by decide +kernel

private theorem ok_root_9_2_11_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.r.l T5_11.r.r suffix16850 = some suffix16876 := by decide +kernel

private theorem ok_root_9_2_11_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.r.r T5_11.r.l suffix16876 = some suffix16901 := by decide +kernel

private theorem ok_root_9_2_11_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.r T3_9.l.l T4_2.r.r T5_11.r.r suffix16901 = some suffix16902 := by decide +kernel

private theorem ok_root_9_2_11_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.r.l T5_11.r.l suffix16902 = some suffix16935 := by decide +kernel

private theorem ok_root_9_2_11_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.r.l T5_11.r.r suffix16935 = some suffix16967 := by decide +kernel

private theorem ok_root_9_2_11_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.r.r T5_11.r.l suffix16967 = some suffix16994 := by decide +kernel

private theorem ok_root_9_2_11_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_9.r.r T3_9.l.r T4_2.r.r T5_11.r.r suffix16994 = some suffix16995 := by decide +kernel

private theorem ok_root_9_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_9.r T3_9.l T4_2.r T5_11.r suffix16669 = some suffix16995 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_9.l T4_2.r T5_11.r suffix16670 = some suffix16995
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16746)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16676)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16671)
            · exact ok_root_9_2_11_b27_b0
            · exact ok_root_9_2_11_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16673)
            · exact ok_root_9_2_11_b27_b2
            · exact ok_root_9_2_11_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16674)
            · exact ok_root_9_2_11_b27_b4
            · exact ok_root_9_2_11_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16676)
            · exact ok_root_9_2_11_b27_b6
            · exact ok_root_9_2_11_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16712)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16709)
            · exact ok_root_9_2_11_b27_b8
            · exact ok_root_9_2_11_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16711)
            · exact ok_root_9_2_11_b27_b10
            · exact ok_root_9_2_11_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16743)
            · exact ok_root_9_2_11_b27_b12
            · exact ok_root_9_2_11_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16745)
            · exact ok_root_9_2_11_b27_b14
            · exact ok_root_9_2_11_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16817)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16782)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16779)
            · exact ok_root_9_2_11_b27_b16
            · exact ok_root_9_2_11_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16781)
            · exact ok_root_9_2_11_b27_b18
            · exact ok_root_9_2_11_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16814)
            · exact ok_root_9_2_11_b27_b20
            · exact ok_root_9_2_11_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16816)
            · exact ok_root_9_2_11_b27_b22
            · exact ok_root_9_2_11_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16850)
            · exact ok_root_9_2_11_b27_b24
            · exact ok_root_9_2_11_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16901)
            · exact ok_root_9_2_11_b27_b26
            · exact ok_root_9_2_11_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16935)
            · exact ok_root_9_2_11_b27_b28
            · exact ok_root_9_2_11_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16994)
            · exact ok_root_9_2_11_b27_b30
            · exact ok_root_9_2_11_b27_b31

private theorem ok_root_9_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_9.r T4_2.l T5_11.l suffix16995 = some suffix17182 := by decide +kernel

private theorem ok_root_9_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_9.r T4_2.l T5_11.r suffix17182 = some suffix17304 := by decide +kernel

private theorem ok_root_9_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_9.r T3_9.r T4_2.r T5_11.l suffix17304 = some suffix17384 := by decide +kernel

private theorem ok_root_9_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_9.r T3_9.r T4_2.r T5_11.r suffix17384 = some suffix17432 := by decide +kernel

private theorem ok_root_9_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_9.v).add T4_2.v).add T5_11.v) T1_6 T2_9 T3_9 T4_2 T5_11 suffix13111 = some suffix17432 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_9 T4_2 T5_11 suffix13112 = some suffix17432
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13794)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13238)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13237)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13229)
            · exact ok_root_9_2_11_b0
            · exact ok_root_9_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13236)
            · exact ok_root_9_2_11_b2
            · exact ok_root_9_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13238)
            · exact ok_root_9_2_11_b4
            · exact ok_root_9_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13238)
            · exact ok_root_9_2_11_b6
            · exact ok_root_9_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13781)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13630)
            · exact ok_root_9_2_11_b8
            · exact ok_root_9_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13780)
            · exact ok_root_9_2_11_b10
            · exact ok_root_9_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13786)
            · exact ok_root_9_2_11_b12
            · exact ok_root_9_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13793)
            · exact ok_root_9_2_11_b14
            · exact ok_root_9_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14433)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14418)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14248)
            · exact ok_root_9_2_11_b16
            · exact ok_root_9_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14411)
            · exact ok_root_9_2_11_b18
            · exact ok_root_9_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14426)
            · exact ok_root_9_2_11_b20
            · exact ok_root_9_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14432)
            · exact ok_root_9_2_11_b22
            · exact ok_root_9_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16995)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15473)
            · exact ok_root_9_2_11_b24
            · exact ok_root_9_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16669)
            · exact ok_root_9_2_11_b26
            · exact ok_root_9_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17182)
            · exact ok_root_9_2_11_b28
            · exact ok_root_9_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17384)
            · exact ok_root_9_2_11_b30
            · exact ok_root_9_2_11_b31

private theorem ok_root_9_2 : run_root_9 T4_2 suffix12657 = some suffix17432 := by
  have h12 : allH [] run_root_9_2 suffix17432 = some suffix17432 := rfl
  have h11 := prepend (f := run_root_9_2) ok_root_9_2_11 h12
  have h10 := prepend (f := run_root_9_2) ok_root_9_2_10 h11
  have h9 := prepend (f := run_root_9_2) ok_root_9_2_9 h10
  have h8 := prepend (f := run_root_9_2) ok_root_9_2_8 h9
  have h7 := prepend (f := run_root_9_2) ok_root_9_2_7 h8
  have h6 := prepend (f := run_root_9_2) ok_root_9_2_6 h7
  have h5 := prepend (f := run_root_9_2) ok_root_9_2_5 h6
  have h4 := prepend (f := run_root_9_2) ok_root_9_2_4 h5
  have h3 := prepend (f := run_root_9_2) ok_root_9_2_3 h4
  have h2 := prepend (f := run_root_9_2) ok_root_9_2_2 h3
  have h1 := prepend (f := run_root_9_2) ok_root_9_2_1 h2
  have h0 := prepend (f := run_root_9_2) ok_root_9_2_0 h1
  exact h0

private theorem ok_root_9_3 : run_root_9 T4_3 suffix17432 = some suffix17443 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix17443 = some suffix17445 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix17445 = some suffix17447 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix17447 = some suffix17449 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix17449 = some suffix17457 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix17457 = some suffix17471 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix17471 = some suffix17476 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix17476 = some suffix17476 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix17476 = some suffix17476 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix12110 = some suffix17476 := by
  have h12 : allH [] run_root_9 suffix17476 = some suffix17476 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

private theorem ok_root_10 : run_root T3_10 suffix17476 = some suffix17527 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix17527 = some suffix17543 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_9.v) T1_6 T2_9 L3 L4 L5 suffix0 = some suffix17543 := by
  have h12 : allH [] run_root suffix17543 = some suffix17543 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_9 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_09

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_6_9 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_9 L3 L4 L5 hs_6_9 = true := by
  rw [Replay06_09.original]
  exact Replay06_09.checked
#print axioms sub2_6_9
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_6_9 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
