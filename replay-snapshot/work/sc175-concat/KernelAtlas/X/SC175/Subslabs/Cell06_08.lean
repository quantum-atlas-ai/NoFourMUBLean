import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell06_08
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_8.v).add v.v) T1_6 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix49 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_8.v).add T3_1.v).add v.v) T1_6 T2_8 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix49 = some suffix52 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix52 = some suffix55 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix55 = some suffix58 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix58 = some suffix59 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix59 = some suffix60 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix60 = some suffix60 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix60 = some suffix60 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix60 = some suffix60 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix60 = some suffix61 := by decide +kernel

private noncomputable def run_root_1_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_1.v).add T4_9.v).add v.v) T1_6 T2_8 T3_1 T4_9 v

private theorem ok_root_1_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.l T4_9.l T5_0.l suffix62 = some suffix63 := by decide +kernel

private theorem ok_root_1_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.l T4_9.l T5_0.r suffix63 = some suffix63 := by decide +kernel

private theorem ok_root_1_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.l T4_9.r T5_0.l suffix63 = some suffix71 := by decide +kernel

private theorem ok_root_1_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.l T4_9.r T5_0.r suffix71 = some suffix72 := by decide +kernel

private theorem ok_root_1_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.r T4_9.l T5_0.l suffix72 = some suffix72 := by decide +kernel

private theorem ok_root_1_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.r T4_9.l T5_0.r suffix72 = some suffix72 := by decide +kernel

private theorem ok_root_1_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.r T4_9.r T5_0.l suffix72 = some suffix73 := by decide +kernel

private theorem ok_root_1_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.r T4_9.r T5_0.r suffix73 = some suffix74 := by decide +kernel

private theorem ok_root_1_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.l T4_9.l T5_0.l suffix74 = some suffix74 := by decide +kernel

private theorem ok_root_1_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.l T4_9.l T5_0.r suffix74 = some suffix74 := by decide +kernel

private theorem ok_root_1_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.l T4_9.r T5_0.l suffix74 = some suffix74 := by decide +kernel

private theorem ok_root_1_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.l T4_9.r T5_0.r suffix74 = some suffix75 := by decide +kernel

private theorem ok_root_1_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.r T4_9.l T5_0.l suffix75 = some suffix75 := by decide +kernel

private theorem ok_root_1_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.r T4_9.l T5_0.r suffix75 = some suffix75 := by decide +kernel

private theorem ok_root_1_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.r T4_9.r T5_0.l suffix75 = some suffix75 := by decide +kernel

private theorem ok_root_1_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.r T4_9.r T5_0.r suffix75 = some suffix75 := by decide +kernel

private theorem ok_root_1_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.l T4_9.l T5_0.l suffix75 = some suffix78 := by decide +kernel

private theorem ok_root_1_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.l T4_9.l T5_0.r suffix78 = some suffix82 := by decide +kernel

private theorem ok_root_1_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.l T4_9.r T5_0.l suffix82 = some suffix179 := by decide +kernel

private theorem ok_root_1_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.l T4_9.r T5_0.r suffix179 = some suffix395 := by decide +kernel

private theorem ok_root_1_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.r T4_9.l T5_0.l suffix395 = some suffix396 := by decide +kernel

private theorem ok_root_1_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.r T4_9.l T5_0.r suffix396 = some suffix397 := by decide +kernel

private theorem ok_root_1_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.r T4_9.r T5_0.l suffix397 = some suffix450 := by decide +kernel

private theorem ok_root_1_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.r T4_9.r T5_0.r suffix450 = some suffix584 := by decide +kernel

private theorem ok_root_1_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.l T4_9.l T5_0.l suffix584 = some suffix584 := by decide +kernel

private theorem ok_root_1_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.l T4_9.l T5_0.r suffix584 = some suffix585 := by decide +kernel

private theorem ok_root_1_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.l T4_9.r T5_0.l suffix585 = some suffix588 := by decide +kernel

private theorem ok_root_1_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.l T4_9.r T5_0.r suffix588 = some suffix630 := by decide +kernel

private theorem ok_root_1_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.r T4_9.l T5_0.l suffix630 = some suffix630 := by decide +kernel

private theorem ok_root_1_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.r T4_9.l T5_0.r suffix630 = some suffix630 := by decide +kernel

private theorem ok_root_1_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.r T4_9.r T5_0.l suffix630 = some suffix632 := by decide +kernel

private theorem ok_root_1_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.r T4_9.r T5_0.r suffix632 = some suffix669 := by decide +kernel

private theorem ok_root_1_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_1.v).add T4_9.v).add T5_0.v) T1_6 T2_8 T3_1 T4_9 T5_0 suffix61 = some suffix669 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_8 T3_1 T4_9 T5_0 suffix62 = some suffix669
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix72)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix63)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix63)
            · exact ok_root_1_9_0_b0
            · exact ok_root_1_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix71)
            · exact ok_root_1_9_0_b2
            · exact ok_root_1_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix72)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix72)
            · exact ok_root_1_9_0_b4
            · exact ok_root_1_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix73)
            · exact ok_root_1_9_0_b6
            · exact ok_root_1_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
            · exact ok_root_1_9_0_b8
            · exact ok_root_1_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
            · exact ok_root_1_9_0_b10
            · exact ok_root_1_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
            · exact ok_root_1_9_0_b12
            · exact ok_root_1_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
            · exact ok_root_1_9_0_b14
            · exact ok_root_1_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix82)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix78)
            · exact ok_root_1_9_0_b16
            · exact ok_root_1_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix179)
            · exact ok_root_1_9_0_b18
            · exact ok_root_1_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix396)
            · exact ok_root_1_9_0_b20
            · exact ok_root_1_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix450)
            · exact ok_root_1_9_0_b22
            · exact ok_root_1_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
            · exact ok_root_1_9_0_b24
            · exact ok_root_1_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
            · exact ok_root_1_9_0_b26
            · exact ok_root_1_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
            · exact ok_root_1_9_0_b28
            · exact ok_root_1_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
            · exact ok_root_1_9_0_b30
            · exact ok_root_1_9_0_b31

private theorem ok_root_1_9_1 : run_root_1_9 T5_1 suffix669 = some suffix735 := by decide +kernel

private theorem ok_root_1_9_2 : run_root_1_9 T5_2 suffix735 = some suffix735 := by decide +kernel

private theorem ok_root_1_9_3 : run_root_1_9 T5_3 suffix735 = some suffix735 := by decide +kernel

private theorem ok_root_1_9_4 : run_root_1_9 T5_4 suffix735 = some suffix735 := by decide +kernel

private theorem ok_root_1_9_5 : run_root_1_9 T5_5 suffix735 = some suffix735 := by decide +kernel

private theorem ok_root_1_9_6 : run_root_1_9 T5_6 suffix735 = some suffix735 := by decide +kernel

private theorem ok_root_1_9_7 : run_root_1_9 T5_7 suffix735 = some suffix735 := by decide +kernel

private theorem ok_root_1_9_8 : run_root_1_9 T5_8 suffix735 = some suffix735 := by decide +kernel

private theorem ok_root_1_9_9 : run_root_1_9 T5_9 suffix735 = some suffix735 := by decide +kernel

private theorem ok_root_1_9_10 : run_root_1_9 T5_10 suffix735 = some suffix735 := by decide +kernel

private theorem ok_root_1_9_11 : run_root_1_9 T5_11 suffix735 = some suffix739 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix61 = some suffix739 := by
  have h12 : allH [] run_root_1_9 suffix739 = some suffix739 := rfl
  have h11 := prepend (f := run_root_1_9) ok_root_1_9_11 h12
  have h10 := prepend (f := run_root_1_9) ok_root_1_9_10 h11
  have h9 := prepend (f := run_root_1_9) ok_root_1_9_9 h10
  have h8 := prepend (f := run_root_1_9) ok_root_1_9_8 h9
  have h7 := prepend (f := run_root_1_9) ok_root_1_9_7 h8
  have h6 := prepend (f := run_root_1_9) ok_root_1_9_6 h7
  have h5 := prepend (f := run_root_1_9) ok_root_1_9_5 h6
  have h4 := prepend (f := run_root_1_9) ok_root_1_9_4 h5
  have h3 := prepend (f := run_root_1_9) ok_root_1_9_3 h4
  have h2 := prepend (f := run_root_1_9) ok_root_1_9_2 h3
  have h1 := prepend (f := run_root_1_9) ok_root_1_9_1 h2
  have h0 := prepend (f := run_root_1_9) ok_root_1_9_0 h1
  exact h0

private noncomputable def run_root_1_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_1.v).add T4_10.v).add v.v) T1_6 T2_8 T3_1 T4_10 v

private theorem ok_root_1_10_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.l T4_10.l T5_0.l suffix740 = some suffix741 := by decide +kernel

private theorem ok_root_1_10_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.l T4_10.l T5_0.r suffix741 = some suffix758 := by decide +kernel

private theorem ok_root_1_10_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.l T4_10.r T5_0.l suffix758 = some suffix759 := by decide +kernel

private theorem ok_root_1_10_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.l T4_10.r T5_0.r suffix759 = some suffix766 := by decide +kernel

private theorem ok_root_1_10_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.r T4_10.l T5_0.l suffix766 = some suffix767 := by decide +kernel

private theorem ok_root_1_10_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.r T4_10.l T5_0.r suffix767 = some suffix774 := by decide +kernel

private theorem ok_root_1_10_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.r T4_10.r T5_0.l suffix774 = some suffix775 := by decide +kernel

private theorem ok_root_1_10_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.r T4_10.r T5_0.r suffix775 = some suffix776 := by decide +kernel

private theorem ok_root_1_10_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.l T4_10.l T5_0.l suffix776 = some suffix777 := by decide +kernel

private theorem ok_root_1_10_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.l T4_10.l T5_0.r suffix777 = some suffix778 := by decide +kernel

private theorem ok_root_1_10_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.l T4_10.r T5_0.l suffix778 = some suffix778 := by decide +kernel

private theorem ok_root_1_10_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.l T4_10.r T5_0.r suffix778 = some suffix779 := by decide +kernel

private theorem ok_root_1_10_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.r T4_10.l T5_0.l suffix779 = some suffix779 := by decide +kernel

private theorem ok_root_1_10_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.r T4_10.l T5_0.r suffix779 = some suffix780 := by decide +kernel

private theorem ok_root_1_10_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.r T4_10.r T5_0.l suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_1_10_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.r T4_10.r T5_0.r suffix780 = some suffix781 := by decide +kernel

private theorem ok_root_1_10_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.l T4_10.l T5_0.l suffix781 = some suffix902 := by decide +kernel

private theorem ok_root_1_10_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.l suffix903 = some suffix904 := by decide +kernel

private theorem ok_root_1_10_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.r suffix904 = some suffix905 := by decide +kernel

private theorem ok_root_1_10_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.l suffix905 = some suffix906 := by decide +kernel

private theorem ok_root_1_10_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.r suffix906 = some suffix907 := by decide +kernel

private theorem ok_root_1_10_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.l suffix907 = some suffix908 := by decide +kernel

private theorem ok_root_1_10_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.r suffix908 = some suffix909 := by decide +kernel

private theorem ok_root_1_10_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.l suffix909 = some suffix942 := by decide +kernel

private theorem ok_root_1_10_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.r suffix942 = some suffix966 := by decide +kernel

private theorem ok_root_1_10_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.l suffix966 = some suffix967 := by decide +kernel

private theorem ok_root_1_10_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.r suffix967 = some suffix968 := by decide +kernel

private theorem ok_root_1_10_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.l suffix968 = some suffix969 := by decide +kernel

private theorem ok_root_1_10_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.r suffix969 = some suffix970 := by decide +kernel

private theorem ok_root_1_10_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.l suffix970 = some suffix971 := by decide +kernel

private theorem ok_root_1_10_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.r suffix971 = some suffix1003 := by decide +kernel

private theorem ok_root_1_10_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.l suffix1003 = some suffix1035 := by decide +kernel

private theorem ok_root_1_10_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.r suffix1035 = some suffix1068 := by decide +kernel

private theorem ok_root_1_10_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.l suffix1068 = some suffix1069 := by decide +kernel

private theorem ok_root_1_10_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.r suffix1069 = some suffix1070 := by decide +kernel

private theorem ok_root_1_10_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.l suffix1070 = some suffix1071 := by decide +kernel

private theorem ok_root_1_10_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.r suffix1071 = some suffix1072 := by decide +kernel

private theorem ok_root_1_10_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.l suffix1072 = some suffix1105 := by decide +kernel

private theorem ok_root_1_10_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.r suffix1105 = some suffix1138 := by decide +kernel

private theorem ok_root_1_10_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.l suffix1138 = some suffix1171 := by decide +kernel

private theorem ok_root_1_10_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.r suffix1171 = some suffix1204 := by decide +kernel

private theorem ok_root_1_10_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.l suffix1204 = some suffix1205 := by decide +kernel

private theorem ok_root_1_10_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.r suffix1205 = some suffix1206 := by decide +kernel

private theorem ok_root_1_10_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.l suffix1206 = some suffix1207 := by decide +kernel

private theorem ok_root_1_10_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.r suffix1207 = some suffix1208 := by decide +kernel

private theorem ok_root_1_10_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.l suffix1208 = some suffix1241 := by decide +kernel

private theorem ok_root_1_10_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.r suffix1241 = some suffix1274 := by decide +kernel

private theorem ok_root_1_10_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.l suffix1274 = some suffix1307 := by decide +kernel

private theorem ok_root_1_10_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.r suffix1307 = some suffix1340 := by decide +kernel

private theorem ok_root_1_10_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.l T4_10.l T5_0.r suffix902 = some suffix1340 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_8.l T3_1.l T4_10.l T5_0.r suffix903 = some suffix1340
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1068)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix904)
            · exact ok_root_1_10_0_b17_b0
            · exact ok_root_1_10_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
            · exact ok_root_1_10_0_b17_b2
            · exact ok_root_1_10_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
            · exact ok_root_1_10_0_b17_b4
            · exact ok_root_1_10_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
            · exact ok_root_1_10_0_b17_b6
            · exact ok_root_1_10_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix970)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
            · exact ok_root_1_10_0_b17_b8
            · exact ok_root_1_10_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix969)
            · exact ok_root_1_10_0_b17_b10
            · exact ok_root_1_10_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
            · exact ok_root_1_10_0_b17_b12
            · exact ok_root_1_10_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1035)
            · exact ok_root_1_10_0_b17_b14
            · exact ok_root_1_10_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1204)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
            · exact ok_root_1_10_0_b17_b16
            · exact ok_root_1_10_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_1_10_0_b17_b18
            · exact ok_root_1_10_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
            · exact ok_root_1_10_0_b17_b20
            · exact ok_root_1_10_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
            · exact ok_root_1_10_0_b17_b22
            · exact ok_root_1_10_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1205)
            · exact ok_root_1_10_0_b17_b24
            · exact ok_root_1_10_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
            · exact ok_root_1_10_0_b17_b26
            · exact ok_root_1_10_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1241)
            · exact ok_root_1_10_0_b17_b28
            · exact ok_root_1_10_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1307)
            · exact ok_root_1_10_0_b17_b30
            · exact ok_root_1_10_0_b17_b31

private theorem ok_root_1_10_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.l T4_10.r T5_0.l suffix1340 = some suffix1349 := by decide +kernel

private theorem ok_root_1_10_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.l T4_10.r T5_0.r suffix1349 = some suffix1485 := by decide +kernel

private theorem ok_root_1_10_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.r T4_10.l T5_0.l suffix1485 = some suffix1620 := by decide +kernel

private theorem ok_root_1_10_0_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.l suffix1621 = some suffix1622 := by decide +kernel

private theorem ok_root_1_10_0_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.r suffix1622 = some suffix1623 := by decide +kernel

private theorem ok_root_1_10_0_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.l suffix1623 = some suffix1624 := by decide +kernel

private theorem ok_root_1_10_0_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.r suffix1624 = some suffix1635 := by decide +kernel

private theorem ok_root_1_10_0_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.l suffix1635 = some suffix1636 := by decide +kernel

private theorem ok_root_1_10_0_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.r suffix1636 = some suffix1636 := by decide +kernel

private theorem ok_root_1_10_0_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.l suffix1636 = some suffix1637 := by decide +kernel

private theorem ok_root_1_10_0_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.r suffix1637 = some suffix1638 := by decide +kernel

private theorem ok_root_1_10_0_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.l suffix1638 = some suffix1639 := by decide +kernel

private theorem ok_root_1_10_0_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.r suffix1639 = some suffix1640 := by decide +kernel

private theorem ok_root_1_10_0_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.l suffix1640 = some suffix1641 := by decide +kernel

private theorem ok_root_1_10_0_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.r suffix1641 = some suffix1665 := by decide +kernel

private theorem ok_root_1_10_0_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.l suffix1665 = some suffix1666 := by decide +kernel

private theorem ok_root_1_10_0_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.r suffix1666 = some suffix1667 := by decide +kernel

private theorem ok_root_1_10_0_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.l suffix1667 = some suffix1668 := by decide +kernel

private theorem ok_root_1_10_0_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.r suffix1668 = some suffix1669 := by decide +kernel

private theorem ok_root_1_10_0_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.l suffix1669 = some suffix1702 := by decide +kernel

private theorem ok_root_1_10_0_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.r suffix1702 = some suffix1727 := by decide +kernel

private theorem ok_root_1_10_0_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.l suffix1727 = some suffix1760 := by decide +kernel

private theorem ok_root_1_10_0_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.r suffix1760 = some suffix1791 := by decide +kernel

private theorem ok_root_1_10_0_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.l suffix1791 = some suffix1810 := by decide +kernel

private theorem ok_root_1_10_0_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.r suffix1810 = some suffix1811 := by decide +kernel

private theorem ok_root_1_10_0_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.l suffix1811 = some suffix1822 := by decide +kernel

private theorem ok_root_1_10_0_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.r suffix1822 = some suffix1823 := by decide +kernel

private theorem ok_root_1_10_0_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.l suffix1823 = some suffix1856 := by decide +kernel

private theorem ok_root_1_10_0_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.r suffix1856 = some suffix1889 := by decide +kernel

private theorem ok_root_1_10_0_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.l suffix1889 = some suffix1922 := by decide +kernel

private theorem ok_root_1_10_0_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.r suffix1922 = some suffix1955 := by decide +kernel

private theorem ok_root_1_10_0_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.l suffix1955 = some suffix1979 := by decide +kernel

private theorem ok_root_1_10_0_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.r suffix1979 = some suffix2001 := by decide +kernel

private theorem ok_root_1_10_0_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.l suffix2001 = some suffix2024 := by decide +kernel

private theorem ok_root_1_10_0_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.r suffix2024 = some suffix2049 := by decide +kernel

private theorem ok_root_1_10_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.r T4_10.l T5_0.r suffix1620 = some suffix2049 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_8.l T3_1.r T4_10.l T5_0.r suffix1621 = some suffix2049
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1638)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1635)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
            · exact ok_root_1_10_0_b21_b0
            · exact ok_root_1_10_0_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
            · exact ok_root_1_10_0_b21_b2
            · exact ok_root_1_10_0_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1636)
            · exact ok_root_1_10_0_b21_b4
            · exact ok_root_1_10_0_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1637)
            · exact ok_root_1_10_0_b21_b6
            · exact ok_root_1_10_0_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1639)
            · exact ok_root_1_10_0_b21_b8
            · exact ok_root_1_10_0_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1641)
            · exact ok_root_1_10_0_b21_b10
            · exact ok_root_1_10_0_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
            · exact ok_root_1_10_0_b21_b12
            · exact ok_root_1_10_0_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
            · exact ok_root_1_10_0_b21_b14
            · exact ok_root_1_10_0_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1823)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
            · exact ok_root_1_10_0_b21_b16
            · exact ok_root_1_10_0_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1760)
            · exact ok_root_1_10_0_b21_b18
            · exact ok_root_1_10_0_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1810)
            · exact ok_root_1_10_0_b21_b20
            · exact ok_root_1_10_0_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1822)
            · exact ok_root_1_10_0_b21_b22
            · exact ok_root_1_10_0_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1856)
            · exact ok_root_1_10_0_b21_b24
            · exact ok_root_1_10_0_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
            · exact ok_root_1_10_0_b21_b26
            · exact ok_root_1_10_0_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
            · exact ok_root_1_10_0_b21_b28
            · exact ok_root_1_10_0_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2024)
            · exact ok_root_1_10_0_b21_b30
            · exact ok_root_1_10_0_b21_b31

private theorem ok_root_1_10_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.r T4_10.r T5_0.l suffix2049 = some suffix2055 := by decide +kernel

private theorem ok_root_1_10_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.r T4_10.r T5_0.r suffix2055 = some suffix2164 := by decide +kernel

private theorem ok_root_1_10_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.l T4_10.l T5_0.l suffix2164 = some suffix2165 := by decide +kernel

private theorem ok_root_1_10_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.l T4_10.l T5_0.r suffix2165 = some suffix2291 := by decide +kernel

private theorem ok_root_1_10_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.l T4_10.r T5_0.l suffix2291 = some suffix2292 := by decide +kernel

private theorem ok_root_1_10_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.l T4_10.r T5_0.r suffix2292 = some suffix2341 := by decide +kernel

private theorem ok_root_1_10_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.r T4_10.l T5_0.l suffix2341 = some suffix2348 := by decide +kernel

private theorem ok_root_1_10_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.r T4_10.l T5_0.r suffix2348 = some suffix2528 := by decide +kernel

private theorem ok_root_1_10_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.r T4_10.r T5_0.l suffix2528 = some suffix2529 := by decide +kernel

private theorem ok_root_1_10_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.r T4_10.r T5_0.r suffix2529 = some suffix2597 := by decide +kernel

private theorem ok_root_1_10_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_1.v).add T4_10.v).add T5_0.v) T1_6 T2_8 T3_1 T4_10 T5_0 suffix739 = some suffix2597 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_8 T3_1 T4_10 T5_0 suffix740 = some suffix2597
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix781)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
            · exact ok_root_1_10_0_b0
            · exact ok_root_1_10_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix759)
            · exact ok_root_1_10_0_b2
            · exact ok_root_1_10_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix767)
            · exact ok_root_1_10_0_b4
            · exact ok_root_1_10_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix775)
            · exact ok_root_1_10_0_b6
            · exact ok_root_1_10_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix777)
            · exact ok_root_1_10_0_b8
            · exact ok_root_1_10_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
            · exact ok_root_1_10_0_b10
            · exact ok_root_1_10_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix779)
            · exact ok_root_1_10_0_b12
            · exact ok_root_1_10_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix780)
            · exact ok_root_1_10_0_b14
            · exact ok_root_1_10_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1485)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
            · exact ok_root_1_10_0_b16
            · exact ok_root_1_10_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1349)
            · exact ok_root_1_10_0_b18
            · exact ok_root_1_10_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
            · exact ok_root_1_10_0_b20
            · exact ok_root_1_10_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
            · exact ok_root_1_10_0_b22
            · exact ok_root_1_10_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2165)
            · exact ok_root_1_10_0_b24
            · exact ok_root_1_10_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
            · exact ok_root_1_10_0_b26
            · exact ok_root_1_10_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
            · exact ok_root_1_10_0_b28
            · exact ok_root_1_10_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2529)
            · exact ok_root_1_10_0_b30
            · exact ok_root_1_10_0_b31

private theorem ok_root_1_10_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_6.l T2_8.l T3_1.l T4_10.l T5_1.l suffix2598 = some suffix2599 := by decide +kernel

private theorem ok_root_1_10_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_6.l T2_8.l T3_1.l T4_10.l T5_1.r suffix2599 = some suffix2599 := by decide +kernel

private theorem ok_root_1_10_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_6.l T2_8.l T3_1.l T4_10.r T5_1.l suffix2599 = some suffix2600 := by decide +kernel

private theorem ok_root_1_10_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_6.l T2_8.l T3_1.l T4_10.r T5_1.r suffix2600 = some suffix2600 := by decide +kernel

private theorem ok_root_1_10_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_6.l T2_8.l T3_1.r T4_10.l T5_1.l suffix2600 = some suffix2601 := by decide +kernel

private theorem ok_root_1_10_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_6.l T2_8.l T3_1.r T4_10.l T5_1.r suffix2601 = some suffix2601 := by decide +kernel

private theorem ok_root_1_10_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_6.l T2_8.l T3_1.r T4_10.r T5_1.l suffix2601 = some suffix2602 := by decide +kernel

private theorem ok_root_1_10_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_6.l T2_8.l T3_1.r T4_10.r T5_1.r suffix2602 = some suffix2602 := by decide +kernel

private theorem ok_root_1_10_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_6.l T2_8.r T3_1.l T4_10.l T5_1.l suffix2602 = some suffix2603 := by decide +kernel

private theorem ok_root_1_10_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_6.l T2_8.r T3_1.l T4_10.l T5_1.r suffix2603 = some suffix2603 := by decide +kernel

private theorem ok_root_1_10_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_6.l T2_8.r T3_1.l T4_10.r T5_1.l suffix2603 = some suffix2604 := by decide +kernel

private theorem ok_root_1_10_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_6.l T2_8.r T3_1.l T4_10.r T5_1.r suffix2604 = some suffix2604 := by decide +kernel

private theorem ok_root_1_10_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_6.l T2_8.r T3_1.r T4_10.l T5_1.l suffix2604 = some suffix2605 := by decide +kernel

private theorem ok_root_1_10_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_6.l T2_8.r T3_1.r T4_10.l T5_1.r suffix2605 = some suffix2605 := by decide +kernel

private theorem ok_root_1_10_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_6.l T2_8.r T3_1.r T4_10.r T5_1.l suffix2605 = some suffix2606 := by decide +kernel

private theorem ok_root_1_10_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_6.l T2_8.r T3_1.r T4_10.r T5_1.r suffix2606 = some suffix2606 := by decide +kernel

private theorem ok_root_1_10_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_6.r T2_8.l T3_1.l T4_10.l T5_1.l suffix2606 = some suffix2691 := by decide +kernel

private theorem ok_root_1_10_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_6.r T2_8.l T3_1.l T4_10.l T5_1.r suffix2691 = some suffix2691 := by decide +kernel

private theorem ok_root_1_10_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_6.r T2_8.l T3_1.l T4_10.r T5_1.l suffix2691 = some suffix2738 := by decide +kernel

private theorem ok_root_1_10_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_6.r T2_8.l T3_1.l T4_10.r T5_1.r suffix2738 = some suffix2739 := by decide +kernel

private theorem ok_root_1_10_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_6.r T2_8.l T3_1.r T4_10.l T5_1.l suffix2739 = some suffix2810 := by decide +kernel

private theorem ok_root_1_10_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_6.r T2_8.l T3_1.r T4_10.l T5_1.r suffix2810 = some suffix2810 := by decide +kernel

private theorem ok_root_1_10_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_6.r T2_8.l T3_1.r T4_10.r T5_1.l suffix2810 = some suffix2847 := by decide +kernel

private theorem ok_root_1_10_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_6.r T2_8.l T3_1.r T4_10.r T5_1.r suffix2847 = some suffix2848 := by decide +kernel

private theorem ok_root_1_10_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_6.r T2_8.r T3_1.l T4_10.l T5_1.l suffix2848 = some suffix2985 := by decide +kernel

private theorem ok_root_1_10_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_6.r T2_8.r T3_1.l T4_10.l T5_1.r suffix2985 = some suffix2986 := by decide +kernel

private theorem ok_root_1_10_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_6.r T2_8.r T3_1.l T4_10.r T5_1.l suffix2986 = some suffix3099 := by decide +kernel

private theorem ok_root_1_10_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_6.r T2_8.r T3_1.l T4_10.r T5_1.r suffix3099 = some suffix3100 := by decide +kernel

private theorem ok_root_1_10_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_6.r T2_8.r T3_1.r T4_10.l T5_1.l suffix3100 = some suffix3241 := by decide +kernel

private theorem ok_root_1_10_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_6.r T2_8.r T3_1.r T4_10.l T5_1.r suffix3241 = some suffix3242 := by decide +kernel

private theorem ok_root_1_10_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_6.r T2_8.r T3_1.r T4_10.r T5_1.l suffix3242 = some suffix3360 := by decide +kernel

private theorem ok_root_1_10_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_6.r T2_8.r T3_1.r T4_10.r T5_1.r suffix3360 = some suffix3362 := by decide +kernel

private theorem ok_root_1_10_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_1.v).add T4_10.v).add T5_1.v) T1_6 T2_8 T3_1 T4_10 T5_1 suffix2597 = some suffix3362 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_8 T3_1 T4_10 T5_1 suffix2598 = some suffix3362
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2606)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2602)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2600)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
            · exact ok_root_1_10_1_b0
            · exact ok_root_1_10_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2600)
            · exact ok_root_1_10_1_b2
            · exact ok_root_1_10_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2601)
            · exact ok_root_1_10_1_b4
            · exact ok_root_1_10_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2602)
            · exact ok_root_1_10_1_b6
            · exact ok_root_1_10_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2603)
            · exact ok_root_1_10_1_b8
            · exact ok_root_1_10_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2604)
            · exact ok_root_1_10_1_b10
            · exact ok_root_1_10_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2605)
            · exact ok_root_1_10_1_b12
            · exact ok_root_1_10_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2606)
            · exact ok_root_1_10_1_b14
            · exact ok_root_1_10_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
            · exact ok_root_1_10_1_b16
            · exact ok_root_1_10_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
            · exact ok_root_1_10_1_b18
            · exact ok_root_1_10_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2810)
            · exact ok_root_1_10_1_b20
            · exact ok_root_1_10_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
            · exact ok_root_1_10_1_b22
            · exact ok_root_1_10_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3100)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2985)
            · exact ok_root_1_10_1_b24
            · exact ok_root_1_10_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3099)
            · exact ok_root_1_10_1_b26
            · exact ok_root_1_10_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3241)
            · exact ok_root_1_10_1_b28
            · exact ok_root_1_10_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3360)
            · exact ok_root_1_10_1_b30
            · exact ok_root_1_10_1_b31

private theorem ok_root_1_10_2 : run_root_1_10 T5_2 suffix3362 = some suffix3363 := by decide +kernel

private theorem ok_root_1_10_3 : run_root_1_10 T5_3 suffix3363 = some suffix3363 := by decide +kernel

private theorem ok_root_1_10_4 : run_root_1_10 T5_4 suffix3363 = some suffix3363 := by decide +kernel

private theorem ok_root_1_10_5 : run_root_1_10 T5_5 suffix3363 = some suffix3363 := by decide +kernel

private theorem ok_root_1_10_6 : run_root_1_10 T5_6 suffix3363 = some suffix3363 := by decide +kernel

private theorem ok_root_1_10_7 : run_root_1_10 T5_7 suffix3363 = some suffix3363 := by decide +kernel

private theorem ok_root_1_10_8 : run_root_1_10 T5_8 suffix3363 = some suffix3363 := by decide +kernel

private theorem ok_root_1_10_9 : run_root_1_10 T5_9 suffix3363 = some suffix3364 := by decide +kernel

private theorem ok_root_1_10_10 : run_root_1_10 T5_10 suffix3364 = some suffix3365 := by decide +kernel

private theorem ok_root_1_10_11 : run_root_1_10 T5_11 suffix3365 = some suffix3371 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix739 = some suffix3371 := by
  have h12 : allH [] run_root_1_10 suffix3371 = some suffix3371 := rfl
  have h11 := prepend (f := run_root_1_10) ok_root_1_10_11 h12
  have h10 := prepend (f := run_root_1_10) ok_root_1_10_10 h11
  have h9 := prepend (f := run_root_1_10) ok_root_1_10_9 h10
  have h8 := prepend (f := run_root_1_10) ok_root_1_10_8 h9
  have h7 := prepend (f := run_root_1_10) ok_root_1_10_7 h8
  have h6 := prepend (f := run_root_1_10) ok_root_1_10_6 h7
  have h5 := prepend (f := run_root_1_10) ok_root_1_10_5 h6
  have h4 := prepend (f := run_root_1_10) ok_root_1_10_4 h5
  have h3 := prepend (f := run_root_1_10) ok_root_1_10_3 h4
  have h2 := prepend (f := run_root_1_10) ok_root_1_10_2 h3
  have h1 := prepend (f := run_root_1_10) ok_root_1_10_1 h2
  have h0 := prepend (f := run_root_1_10) ok_root_1_10_0 h1
  exact h0

private theorem ok_root_1_11 : run_root_1 T4_11 suffix3371 = some suffix3396 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix49 = some suffix3396 := by
  have h12 : allH [] run_root_1 suffix3396 = some suffix3396 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix3396 = some suffix3435 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix3435 = some suffix3461 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_8.v).add T3_4.v).add v.v) T1_6 T2_8 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix3461 = some suffix3461 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix3461 = some suffix3461 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix3461 = some suffix3461 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix3461 = some suffix3461 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix3461 = some suffix3461 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix3461 = some suffix3461 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix3461 = some suffix3461 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix3461 = some suffix3461 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix3461 = some suffix3462 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix3462 = some suffix3571 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix3571 = some suffix3719 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix3719 = some suffix3722 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix3461 = some suffix3722 := by
  have h12 : allH [] run_root_4 suffix3722 = some suffix3722 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix3722 = some suffix3748 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix3748 = some suffix3763 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix3763 = some suffix3803 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix3803 = some suffix3941 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3941 = some suffix4005 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4005 = some suffix4024 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4024 = some suffix4031 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_8.v) T1_6 T2_8 L3 L4 L5 suffix0 = some suffix4031 := by
  have h12 : allH [] run_root suffix4031 = some suffix4031 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_08

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_6_8 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_8 L3 L4 L5 hs_6_8 = true := by
  rw [Replay06_08.original]
  exact Replay06_08.checked
#print axioms sub2_6_8
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_6_8 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
