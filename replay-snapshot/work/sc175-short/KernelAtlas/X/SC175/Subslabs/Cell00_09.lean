import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell00_09
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_9.v).add v.v) T1_0 T2_9 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix58 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_9.v).add T3_1.v).add v.v) T1_0 T2_9 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix58 = some suffix60 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix60 = some suffix83 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix83 = some suffix95 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix95 = some suffix96 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix96 = some suffix97 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix97 = some suffix99 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix99 = some suffix103 := by decide +kernel

private noncomputable def run_root_1_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_1.v).add T4_7.v).add v.v) T1_0 T2_9 T3_1 T4_7 v

private theorem ok_root_1_7_0 : run_root_1_7 T5_0 suffix103 = some suffix103 := by decide +kernel

private theorem ok_root_1_7_1 : run_root_1_7 T5_1 suffix103 = some suffix103 := by decide +kernel

private theorem ok_root_1_7_2 : run_root_1_7 T5_2 suffix103 = some suffix103 := by decide +kernel

private theorem ok_root_1_7_3 : run_root_1_7 T5_3 suffix103 = some suffix103 := by decide +kernel

private theorem ok_root_1_7_4 : run_root_1_7 T5_4 suffix103 = some suffix103 := by decide +kernel

private theorem ok_root_1_7_5 : run_root_1_7 T5_5 suffix103 = some suffix105 := by decide +kernel

private theorem ok_root_1_7_6 : run_root_1_7 T5_6 suffix105 = some suffix218 := by decide +kernel

private theorem ok_root_1_7_7 : run_root_1_7 T5_7 suffix218 = some suffix413 := by decide +kernel

private theorem ok_root_1_7_8 : run_root_1_7 T5_8 suffix413 = some suffix414 := by decide +kernel

private theorem ok_root_1_7_9 : run_root_1_7 T5_9 suffix414 = some suffix415 := by decide +kernel

private theorem ok_root_1_7_10 : run_root_1_7 T5_10 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_1_7_11 : run_root_1_7 T5_11 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix103 = some suffix415 := by
  have h12 : allH [] run_root_1_7 suffix415 = some suffix415 := rfl
  have h11 := prepend (f := run_root_1_7) ok_root_1_7_11 h12
  have h10 := prepend (f := run_root_1_7) ok_root_1_7_10 h11
  have h9 := prepend (f := run_root_1_7) ok_root_1_7_9 h10
  have h8 := prepend (f := run_root_1_7) ok_root_1_7_8 h9
  have h7 := prepend (f := run_root_1_7) ok_root_1_7_7 h8
  have h6 := prepend (f := run_root_1_7) ok_root_1_7_6 h7
  have h5 := prepend (f := run_root_1_7) ok_root_1_7_5 h6
  have h4 := prepend (f := run_root_1_7) ok_root_1_7_4 h5
  have h3 := prepend (f := run_root_1_7) ok_root_1_7_3 h4
  have h2 := prepend (f := run_root_1_7) ok_root_1_7_2 h3
  have h1 := prepend (f := run_root_1_7) ok_root_1_7_1 h2
  have h0 := prepend (f := run_root_1_7) ok_root_1_7_0 h1
  exact h0

private noncomputable def run_root_1_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_1.v).add T4_8.v).add v.v) T1_0 T2_9 T3_1 T4_8 v

private theorem ok_root_1_8_0 : run_root_1_8 T5_0 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_1_8_1 : run_root_1_8 T5_1 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_1_8_2 : run_root_1_8 T5_2 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_1_8_3 : run_root_1_8 T5_3 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_1_8_4 : run_root_1_8 T5_4 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_1_8_5 : run_root_1_8 T5_5 suffix415 = some suffix416 := by decide +kernel

private theorem ok_root_1_8_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_9.l T3_1.l T4_8.l T5_6.l suffix417 = some suffix418 := by decide +kernel

private theorem ok_root_1_8_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_9.l T3_1.l T4_8.l T5_6.r suffix418 = some suffix421 := by decide +kernel

private theorem ok_root_1_8_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_9.l T3_1.l T4_8.r T5_6.l suffix421 = some suffix421 := by decide +kernel

private theorem ok_root_1_8_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_9.l T3_1.l T4_8.r T5_6.r suffix421 = some suffix421 := by decide +kernel

private theorem ok_root_1_8_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_9.l T3_1.r T4_8.l T5_6.l suffix421 = some suffix421 := by decide +kernel

private theorem ok_root_1_8_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_9.l T3_1.r T4_8.l T5_6.r suffix421 = some suffix422 := by decide +kernel

private theorem ok_root_1_8_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_9.l T3_1.r T4_8.r T5_6.l suffix422 = some suffix422 := by decide +kernel

private theorem ok_root_1_8_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_9.l T3_1.r T4_8.r T5_6.r suffix422 = some suffix422 := by decide +kernel

private theorem ok_root_1_8_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_9.r T3_1.l T4_8.l T5_6.l suffix422 = some suffix430 := by decide +kernel

private theorem ok_root_1_8_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_9.r T3_1.l T4_8.l T5_6.r suffix430 = some suffix527 := by decide +kernel

private theorem ok_root_1_8_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_9.r T3_1.l T4_8.r T5_6.l suffix527 = some suffix527 := by decide +kernel

private theorem ok_root_1_8_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_9.r T3_1.l T4_8.r T5_6.r suffix527 = some suffix530 := by decide +kernel

private theorem ok_root_1_8_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_9.r T3_1.r T4_8.l T5_6.l suffix530 = some suffix531 := by decide +kernel

private theorem ok_root_1_8_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_9.r T3_1.r T4_8.l T5_6.r suffix531 = some suffix584 := by decide +kernel

private theorem ok_root_1_8_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_9.r T3_1.r T4_8.r T5_6.l suffix584 = some suffix584 := by decide +kernel

private theorem ok_root_1_8_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_9.r T3_1.r T4_8.r T5_6.r suffix584 = some suffix586 := by decide +kernel

private theorem ok_root_1_8_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_9.l T3_1.l T4_8.l T5_6.l suffix586 = some suffix586 := by decide +kernel

private theorem ok_root_1_8_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_9.l T3_1.l T4_8.l T5_6.r suffix586 = some suffix590 := by decide +kernel

private theorem ok_root_1_8_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_9.l T3_1.l T4_8.r T5_6.l suffix590 = some suffix590 := by decide +kernel

private theorem ok_root_1_8_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_9.l T3_1.l T4_8.r T5_6.r suffix590 = some suffix591 := by decide +kernel

private theorem ok_root_1_8_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_9.l T3_1.r T4_8.l T5_6.l suffix591 = some suffix591 := by decide +kernel

private theorem ok_root_1_8_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_9.l T3_1.r T4_8.l T5_6.r suffix591 = some suffix592 := by decide +kernel

private theorem ok_root_1_8_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_9.l T3_1.r T4_8.r T5_6.l suffix592 = some suffix592 := by decide +kernel

private theorem ok_root_1_8_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_9.l T3_1.r T4_8.r T5_6.r suffix592 = some suffix592 := by decide +kernel

private theorem ok_root_1_8_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_9.r T3_1.l T4_8.l T5_6.l suffix592 = some suffix593 := by decide +kernel

private theorem ok_root_1_8_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_9.r T3_1.l T4_8.l T5_6.r suffix593 = some suffix809 := by decide +kernel

private theorem ok_root_1_8_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_9.r T3_1.l T4_8.r T5_6.l suffix809 = some suffix810 := by decide +kernel

private theorem ok_root_1_8_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_9.r T3_1.l T4_8.r T5_6.r suffix810 = some suffix852 := by decide +kernel

private theorem ok_root_1_8_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_9.r T3_1.r T4_8.l T5_6.l suffix852 = some suffix853 := by decide +kernel

private theorem ok_root_1_8_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_9.r T3_1.r T4_8.l T5_6.r suffix853 = some suffix987 := by decide +kernel

private theorem ok_root_1_8_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_9.r T3_1.r T4_8.r T5_6.l suffix987 = some suffix987 := by decide +kernel

private theorem ok_root_1_8_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_9.r T3_1.r T4_8.r T5_6.r suffix987 = some suffix1024 := by decide +kernel

private theorem ok_root_1_8_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_1.v).add T4_8.v).add T5_6.v) T1_0 T2_9 T3_1 T4_8 T5_6 suffix416 = some suffix1024 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_1 T4_8 T5_6 suffix417 = some suffix1024
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
            · exact ok_root_1_8_6_b0
            · exact ok_root_1_8_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
            · exact ok_root_1_8_6_b2
            · exact ok_root_1_8_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
            · exact ok_root_1_8_6_b4
            · exact ok_root_1_8_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
            · exact ok_root_1_8_6_b6
            · exact ok_root_1_8_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
            · exact ok_root_1_8_6_b8
            · exact ok_root_1_8_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix527)
            · exact ok_root_1_8_6_b10
            · exact ok_root_1_8_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix531)
            · exact ok_root_1_8_6_b12
            · exact ok_root_1_8_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
            · exact ok_root_1_8_6_b14
            · exact ok_root_1_8_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
            · exact ok_root_1_8_6_b16
            · exact ok_root_1_8_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
            · exact ok_root_1_8_6_b18
            · exact ok_root_1_8_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_1_8_6_b20
            · exact ok_root_1_8_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
            · exact ok_root_1_8_6_b22
            · exact ok_root_1_8_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
            · exact ok_root_1_8_6_b24
            · exact ok_root_1_8_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_1_8_6_b26
            · exact ok_root_1_8_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
            · exact ok_root_1_8_6_b28
            · exact ok_root_1_8_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
            · exact ok_root_1_8_6_b30
            · exact ok_root_1_8_6_b31

private theorem ok_root_1_8_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_9.l T3_1.l T4_8.l T5_7.l suffix1025 = some suffix1029 := by decide +kernel

private theorem ok_root_1_8_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_9.l T3_1.l T4_8.l T5_7.r suffix1029 = some suffix1030 := by decide +kernel

private theorem ok_root_1_8_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_9.l T3_1.l T4_8.r T5_7.l suffix1030 = some suffix1030 := by decide +kernel

private theorem ok_root_1_8_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_9.l T3_1.l T4_8.r T5_7.r suffix1030 = some suffix1030 := by decide +kernel

private theorem ok_root_1_8_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_9.l T3_1.r T4_8.l T5_7.l suffix1030 = some suffix1032 := by decide +kernel

private theorem ok_root_1_8_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_9.l T3_1.r T4_8.l T5_7.r suffix1032 = some suffix1033 := by decide +kernel

private theorem ok_root_1_8_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_9.l T3_1.r T4_8.r T5_7.l suffix1033 = some suffix1033 := by decide +kernel

private theorem ok_root_1_8_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_9.l T3_1.r T4_8.r T5_7.r suffix1033 = some suffix1033 := by decide +kernel

private theorem ok_root_1_8_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_9.r T3_1.l T4_8.l T5_7.l suffix1033 = some suffix1166 := by decide +kernel

private theorem ok_root_1_8_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_9.r T3_1.l T4_8.l T5_7.r suffix1166 = some suffix1170 := by decide +kernel

private theorem ok_root_1_8_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_9.r T3_1.l T4_8.r T5_7.l suffix1170 = some suffix1174 := by decide +kernel

private theorem ok_root_1_8_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_9.r T3_1.l T4_8.r T5_7.r suffix1174 = some suffix1174 := by decide +kernel

private theorem ok_root_1_8_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_9.r T3_1.r T4_8.l T5_7.l suffix1174 = some suffix1293 := by decide +kernel

private theorem ok_root_1_8_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_9.r T3_1.r T4_8.l T5_7.r suffix1293 = some suffix1299 := by decide +kernel

private theorem ok_root_1_8_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_9.r T3_1.r T4_8.r T5_7.l suffix1299 = some suffix1302 := by decide +kernel

private theorem ok_root_1_8_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_9.r T3_1.r T4_8.r T5_7.r suffix1302 = some suffix1303 := by decide +kernel

private theorem ok_root_1_8_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_9.l T3_1.l T4_8.l T5_7.l suffix1303 = some suffix1320 := by decide +kernel

private theorem ok_root_1_8_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_9.l T3_1.l T4_8.l T5_7.r suffix1320 = some suffix1321 := by decide +kernel

private theorem ok_root_1_8_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_9.l T3_1.l T4_8.r T5_7.l suffix1321 = some suffix1322 := by decide +kernel

private theorem ok_root_1_8_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_9.l T3_1.l T4_8.r T5_7.r suffix1322 = some suffix1323 := by decide +kernel

private theorem ok_root_1_8_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_9.l T3_1.r T4_8.l T5_7.l suffix1323 = some suffix1328 := by decide +kernel

private theorem ok_root_1_8_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_9.l T3_1.r T4_8.l T5_7.r suffix1328 = some suffix1329 := by decide +kernel

private theorem ok_root_1_8_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_9.l T3_1.r T4_8.r T5_7.l suffix1329 = some suffix1330 := by decide +kernel

private theorem ok_root_1_8_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_9.l T3_1.r T4_8.r T5_7.r suffix1330 = some suffix1331 := by decide +kernel

private theorem ok_root_1_8_7_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.l.l T4_8.l.l T5_7.l.l suffix1332 = some suffix1333 := by decide +kernel

private theorem ok_root_1_8_7_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.l.l T4_8.l.l T5_7.l.r suffix1333 = some suffix1334 := by decide +kernel

private theorem ok_root_1_8_7_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.l.l T4_8.l.r T5_7.l.l suffix1334 = some suffix1335 := by decide +kernel

private theorem ok_root_1_8_7_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.l.l T4_8.l.r T5_7.l.r suffix1335 = some suffix1336 := by decide +kernel

private theorem ok_root_1_8_7_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.l.r T4_8.l.l T5_7.l.l suffix1336 = some suffix1369 := by decide +kernel

private theorem ok_root_1_8_7_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.l.r T4_8.l.l T5_7.l.r suffix1369 = some suffix1398 := by decide +kernel

private theorem ok_root_1_8_7_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.l.r T4_8.l.r T5_7.l.l suffix1398 = some suffix1425 := by decide +kernel

private theorem ok_root_1_8_7_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.l.r T4_8.l.r T5_7.l.r suffix1425 = some suffix1447 := by decide +kernel

private theorem ok_root_1_8_7_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.l.l T4_8.l.l T5_7.l.l suffix1447 = some suffix1448 := by decide +kernel

private theorem ok_root_1_8_7_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.l.l T4_8.l.l T5_7.l.r suffix1448 = some suffix1449 := by decide +kernel

private theorem ok_root_1_8_7_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.l.l T4_8.l.r T5_7.l.l suffix1449 = some suffix1450 := by decide +kernel

private theorem ok_root_1_8_7_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.l.l T4_8.l.r T5_7.l.r suffix1450 = some suffix1451 := by decide +kernel

private theorem ok_root_1_8_7_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.l.r T4_8.l.l T5_7.l.l suffix1451 = some suffix1484 := by decide +kernel

private theorem ok_root_1_8_7_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.l.r T4_8.l.l T5_7.l.r suffix1484 = some suffix1517 := by decide +kernel

private theorem ok_root_1_8_7_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.l.r T4_8.l.r T5_7.l.l suffix1517 = some suffix1550 := by decide +kernel

private theorem ok_root_1_8_7_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.l.r T4_8.l.r T5_7.l.r suffix1550 = some suffix1583 := by decide +kernel

private theorem ok_root_1_8_7_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.l.l T4_8.l.l T5_7.l.l suffix1583 = some suffix1584 := by decide +kernel

private theorem ok_root_1_8_7_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.l.l T4_8.l.l T5_7.l.r suffix1584 = some suffix1585 := by decide +kernel

private theorem ok_root_1_8_7_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.l.l T4_8.l.r T5_7.l.l suffix1585 = some suffix1586 := by decide +kernel

private theorem ok_root_1_8_7_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.l.l T4_8.l.r T5_7.l.r suffix1586 = some suffix1587 := by decide +kernel

private theorem ok_root_1_8_7_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.l.r T4_8.l.l T5_7.l.l suffix1587 = some suffix1614 := by decide +kernel

private theorem ok_root_1_8_7_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.l.r T4_8.l.l T5_7.l.r suffix1614 = some suffix1637 := by decide +kernel

private theorem ok_root_1_8_7_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.l.r T4_8.l.r T5_7.l.l suffix1637 = some suffix1667 := by decide +kernel

private theorem ok_root_1_8_7_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.l.r T4_8.l.r T5_7.l.r suffix1667 = some suffix1700 := by decide +kernel

private theorem ok_root_1_8_7_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.l.l T4_8.l.l T5_7.l.l suffix1700 = some suffix1701 := by decide +kernel

private theorem ok_root_1_8_7_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.l.l T4_8.l.l T5_7.l.r suffix1701 = some suffix1702 := by decide +kernel

private theorem ok_root_1_8_7_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.l.l T4_8.l.r T5_7.l.l suffix1702 = some suffix1703 := by decide +kernel

private theorem ok_root_1_8_7_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.l.l T4_8.l.r T5_7.l.r suffix1703 = some suffix1704 := by decide +kernel

private theorem ok_root_1_8_7_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.l.r T4_8.l.l T5_7.l.l suffix1704 = some suffix1737 := by decide +kernel

private theorem ok_root_1_8_7_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.l.r T4_8.l.l T5_7.l.r suffix1737 = some suffix1769 := by decide +kernel

private theorem ok_root_1_8_7_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.l.r T4_8.l.r T5_7.l.l suffix1769 = some suffix1802 := by decide +kernel

private theorem ok_root_1_8_7_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.l.r T4_8.l.r T5_7.l.r suffix1802 = some suffix1835 := by decide +kernel

private theorem ok_root_1_8_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_9.r T3_1.l T4_8.l T5_7.l suffix1331 = some suffix1835 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_1.l T4_8.l T5_7.l suffix1332 = some suffix1835
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1583)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
            · exact ok_root_1_8_7_b24_b0
            · exact ok_root_1_8_7_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
            · exact ok_root_1_8_7_b24_b2
            · exact ok_root_1_8_7_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_1_8_7_b24_b4
            · exact ok_root_1_8_7_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
            · exact ok_root_1_8_7_b24_b6
            · exact ok_root_1_8_7_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_1_8_7_b24_b8
            · exact ok_root_1_8_7_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
            · exact ok_root_1_8_7_b24_b10
            · exact ok_root_1_8_7_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1484)
            · exact ok_root_1_8_7_b24_b12
            · exact ok_root_1_8_7_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1550)
            · exact ok_root_1_8_7_b24_b14
            · exact ok_root_1_8_7_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1700)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1587)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1584)
            · exact ok_root_1_8_7_b24_b16
            · exact ok_root_1_8_7_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1586)
            · exact ok_root_1_8_7_b24_b18
            · exact ok_root_1_8_7_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1614)
            · exact ok_root_1_8_7_b24_b20
            · exact ok_root_1_8_7_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
            · exact ok_root_1_8_7_b24_b22
            · exact ok_root_1_8_7_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1704)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
            · exact ok_root_1_8_7_b24_b24
            · exact ok_root_1_8_7_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1703)
            · exact ok_root_1_8_7_b24_b26
            · exact ok_root_1_8_7_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1737)
            · exact ok_root_1_8_7_b24_b28
            · exact ok_root_1_8_7_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1802)
            · exact ok_root_1_8_7_b24_b30
            · exact ok_root_1_8_7_b24_b31

private theorem ok_root_1_8_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_9.r T3_1.l T4_8.l T5_7.r suffix1835 = some suffix1931 := by decide +kernel

private theorem ok_root_1_8_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_9.r T3_1.l T4_8.r T5_7.l suffix1931 = some suffix2115 := by decide +kernel

private theorem ok_root_1_8_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_9.r T3_1.l T4_8.r T5_7.r suffix2115 = some suffix2149 := by decide +kernel

private theorem ok_root_1_8_7_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.r.l T4_8.l.l T5_7.l.l suffix2150 = some suffix2175 := by decide +kernel

private theorem ok_root_1_8_7_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.r.l T4_8.l.l T5_7.l.r suffix2175 = some suffix2196 := by decide +kernel

private theorem ok_root_1_8_7_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.r.l T4_8.l.r T5_7.l.l suffix2196 = some suffix2211 := by decide +kernel

private theorem ok_root_1_8_7_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.r.l T4_8.l.r T5_7.l.r suffix2211 = some suffix2227 := by decide +kernel

private theorem ok_root_1_8_7_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.r.r T4_8.l.l T5_7.l.l suffix2227 = some suffix2228 := by decide +kernel

private theorem ok_root_1_8_7_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.r.r T4_8.l.l T5_7.l.r suffix2228 = some suffix2229 := by decide +kernel

private theorem ok_root_1_8_7_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.l T3_1.r.r T4_8.l.r T5_7.l.l suffix2229 = some suffix2230 := by decide +kernel

private theorem ok_root_1_8_7_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.l T3_1.r.r T4_8.l.r T5_7.l.r suffix2230 = some suffix2231 := by decide +kernel

private theorem ok_root_1_8_7_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.r.l T4_8.l.l T5_7.l.l suffix2231 = some suffix2264 := by decide +kernel

private theorem ok_root_1_8_7_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.r.l T4_8.l.l T5_7.l.r suffix2264 = some suffix2297 := by decide +kernel

private theorem ok_root_1_8_7_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.r.l T4_8.l.r T5_7.l.l suffix2297 = some suffix2330 := by decide +kernel

private theorem ok_root_1_8_7_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.r.l T4_8.l.r T5_7.l.r suffix2330 = some suffix2363 := by decide +kernel

private theorem ok_root_1_8_7_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.r.r T4_8.l.l T5_7.l.l suffix2363 = some suffix2384 := by decide +kernel

private theorem ok_root_1_8_7_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.r.r T4_8.l.l T5_7.l.r suffix2384 = some suffix2405 := by decide +kernel

private theorem ok_root_1_8_7_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_9.r.r T3_1.r.r T4_8.l.r T5_7.l.l suffix2405 = some suffix2429 := by decide +kernel

private theorem ok_root_1_8_7_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_9.r.r T3_1.r.r T4_8.l.r T5_7.l.r suffix2429 = some suffix2455 := by decide +kernel

private theorem ok_root_1_8_7_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.r.l T4_8.l.l T5_7.l.l suffix2455 = some suffix2469 := by decide +kernel

private theorem ok_root_1_8_7_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.r.l T4_8.l.l T5_7.l.r suffix2469 = some suffix2486 := by decide +kernel

private theorem ok_root_1_8_7_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.r.l T4_8.l.r T5_7.l.l suffix2486 = some suffix2507 := by decide +kernel

private theorem ok_root_1_8_7_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.r.l T4_8.l.r T5_7.l.r suffix2507 = some suffix2531 := by decide +kernel

private theorem ok_root_1_8_7_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.r.r T4_8.l.l T5_7.l.l suffix2531 = some suffix2532 := by decide +kernel

private theorem ok_root_1_8_7_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.r.r T4_8.l.l T5_7.l.r suffix2532 = some suffix2533 := by decide +kernel

private theorem ok_root_1_8_7_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.l T3_1.r.r T4_8.l.r T5_7.l.l suffix2533 = some suffix2534 := by decide +kernel

private theorem ok_root_1_8_7_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.l T3_1.r.r T4_8.l.r T5_7.l.r suffix2534 = some suffix2535 := by decide +kernel

private theorem ok_root_1_8_7_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.r.l T4_8.l.l T5_7.l.l suffix2535 = some suffix2566 := by decide +kernel

private theorem ok_root_1_8_7_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.r.l T4_8.l.l T5_7.l.r suffix2566 = some suffix2599 := by decide +kernel

private theorem ok_root_1_8_7_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.r.l T4_8.l.r T5_7.l.l suffix2599 = some suffix2632 := by decide +kernel

private theorem ok_root_1_8_7_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.r.l T4_8.l.r T5_7.l.r suffix2632 = some suffix2665 := by decide +kernel

private theorem ok_root_1_8_7_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.r.r T4_8.l.l T5_7.l.l suffix2665 = some suffix2666 := by decide +kernel

private theorem ok_root_1_8_7_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.r.r T4_8.l.l T5_7.l.r suffix2666 = some suffix2667 := by decide +kernel

private theorem ok_root_1_8_7_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_9.r.r T3_1.r.r T4_8.l.r T5_7.l.l suffix2667 = some suffix2693 := by decide +kernel

private theorem ok_root_1_8_7_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.r.r T4_8.l.r T5_7.l.r suffix2693 = some suffix2726 := by decide +kernel

private theorem ok_root_1_8_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_9.r T3_1.r T4_8.l T5_7.l suffix2149 = some suffix2726 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_1.r T4_8.l T5_7.l suffix2150 = some suffix2726
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2455)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2231)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
            · exact ok_root_1_8_7_b28_b0
            · exact ok_root_1_8_7_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
            · exact ok_root_1_8_7_b28_b2
            · exact ok_root_1_8_7_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
            · exact ok_root_1_8_7_b28_b4
            · exact ok_root_1_8_7_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2230)
            · exact ok_root_1_8_7_b28_b6
            · exact ok_root_1_8_7_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
            · exact ok_root_1_8_7_b28_b8
            · exact ok_root_1_8_7_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
            · exact ok_root_1_8_7_b28_b10
            · exact ok_root_1_8_7_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2384)
            · exact ok_root_1_8_7_b28_b12
            · exact ok_root_1_8_7_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
            · exact ok_root_1_8_7_b28_b14
            · exact ok_root_1_8_7_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2535)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2469)
            · exact ok_root_1_8_7_b28_b16
            · exact ok_root_1_8_7_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
            · exact ok_root_1_8_7_b28_b18
            · exact ok_root_1_8_7_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_1_8_7_b28_b20
            · exact ok_root_1_8_7_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2534)
            · exact ok_root_1_8_7_b28_b22
            · exact ok_root_1_8_7_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_1_8_7_b28_b24
            · exact ok_root_1_8_7_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
            · exact ok_root_1_8_7_b28_b26
            · exact ok_root_1_8_7_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
            · exact ok_root_1_8_7_b28_b28
            · exact ok_root_1_8_7_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2693)
            · exact ok_root_1_8_7_b28_b30
            · exact ok_root_1_8_7_b28_b31

private theorem ok_root_1_8_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_9.r T3_1.r T4_8.l T5_7.r suffix2726 = some suffix2853 := by decide +kernel

private theorem ok_root_1_8_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_9.r T3_1.r T4_8.r T5_7.l suffix2853 = some suffix3066 := by decide +kernel

private theorem ok_root_1_8_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_9.r T3_1.r T4_8.r T5_7.r suffix3066 = some suffix3134 := by decide +kernel

private theorem ok_root_1_8_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_1.v).add T4_8.v).add T5_7.v) T1_0 T2_9 T3_1 T4_8 T5_7 suffix1024 = some suffix3134 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_1 T4_8 T5_7 suffix1025 = some suffix3134
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1303)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1029)
            · exact ok_root_1_8_7_b0
            · exact ok_root_1_8_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
            · exact ok_root_1_8_7_b2
            · exact ok_root_1_8_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
            · exact ok_root_1_8_7_b4
            · exact ok_root_1_8_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
            · exact ok_root_1_8_7_b6
            · exact ok_root_1_8_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1166)
            · exact ok_root_1_8_7_b8
            · exact ok_root_1_8_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
            · exact ok_root_1_8_7_b10
            · exact ok_root_1_8_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1293)
            · exact ok_root_1_8_7_b12
            · exact ok_root_1_8_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
            · exact ok_root_1_8_7_b14
            · exact ok_root_1_8_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
            · exact ok_root_1_8_7_b16
            · exact ok_root_1_8_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
            · exact ok_root_1_8_7_b18
            · exact ok_root_1_8_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1328)
            · exact ok_root_1_8_7_b20
            · exact ok_root_1_8_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_1_8_7_b22
            · exact ok_root_1_8_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2149)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_1_8_7_b24
            · exact ok_root_1_8_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2115)
            · exact ok_root_1_8_7_b26
            · exact ok_root_1_8_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_1_8_7_b28
            · exact ok_root_1_8_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3066)
            · exact ok_root_1_8_7_b30
            · exact ok_root_1_8_7_b31

private theorem ok_root_1_8_8 : run_root_1_8 T5_8 suffix3134 = some suffix3140 := by decide +kernel

private theorem ok_root_1_8_9 : run_root_1_8 T5_9 suffix3140 = some suffix3140 := by decide +kernel

private theorem ok_root_1_8_10 : run_root_1_8 T5_10 suffix3140 = some suffix3140 := by decide +kernel

private theorem ok_root_1_8_11 : run_root_1_8 T5_11 suffix3140 = some suffix3140 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix415 = some suffix3140 := by
  have h12 : allH [] run_root_1_8 suffix3140 = some suffix3140 := rfl
  have h11 := prepend (f := run_root_1_8) ok_root_1_8_11 h12
  have h10 := prepend (f := run_root_1_8) ok_root_1_8_10 h11
  have h9 := prepend (f := run_root_1_8) ok_root_1_8_9 h10
  have h8 := prepend (f := run_root_1_8) ok_root_1_8_8 h9
  have h7 := prepend (f := run_root_1_8) ok_root_1_8_7 h8
  have h6 := prepend (f := run_root_1_8) ok_root_1_8_6 h7
  have h5 := prepend (f := run_root_1_8) ok_root_1_8_5 h6
  have h4 := prepend (f := run_root_1_8) ok_root_1_8_4 h5
  have h3 := prepend (f := run_root_1_8) ok_root_1_8_3 h4
  have h2 := prepend (f := run_root_1_8) ok_root_1_8_2 h3
  have h1 := prepend (f := run_root_1_8) ok_root_1_8_1 h2
  have h0 := prepend (f := run_root_1_8) ok_root_1_8_0 h1
  exact h0

private theorem ok_root_1_9 : run_root_1 T4_9 suffix3140 = some suffix3144 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix3144 = some suffix3144 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix3144 = some suffix3144 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix58 = some suffix3144 := by
  have h12 : allH [] run_root_1 suffix3144 = some suffix3144 := rfl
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

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_9.v).add T3_2.v).add v.v) T1_0 T2_9 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix3144 = some suffix3146 := by decide +kernel

private noncomputable def run_root_2_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_2.v).add T4_1.v).add v.v) T1_0 T2_9 T3_2 T4_1 v

private theorem ok_root_2_1_0 : run_root_2_1 T5_0 suffix3146 = some suffix3146 := by decide +kernel

private theorem ok_root_2_1_1 : run_root_2_1 T5_1 suffix3146 = some suffix3146 := by decide +kernel

private theorem ok_root_2_1_2 : run_root_2_1 T5_2 suffix3146 = some suffix3146 := by decide +kernel

private theorem ok_root_2_1_3 : run_root_2_1 T5_3 suffix3146 = some suffix3147 := by decide +kernel

private theorem ok_root_2_1_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.l T4_1.l T5_4.l suffix3148 = some suffix3151 := by decide +kernel

private theorem ok_root_2_1_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.l T4_1.l T5_4.r suffix3151 = some suffix3168 := by decide +kernel

private theorem ok_root_2_1_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.l T4_1.r T5_4.l suffix3168 = some suffix3185 := by decide +kernel

private theorem ok_root_2_1_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.l T4_1.r T5_4.r suffix3185 = some suffix3429 := by decide +kernel

private theorem ok_root_2_1_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.r T4_1.l T5_4.l suffix3429 = some suffix3430 := by decide +kernel

private theorem ok_root_2_1_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.r T4_1.l T5_4.r suffix3430 = some suffix3431 := by decide +kernel

private theorem ok_root_2_1_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.r T4_1.r T5_4.l suffix3431 = some suffix3438 := by decide +kernel

private theorem ok_root_2_1_4_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.l T5_4.r.l suffix3439 = some suffix3440 := by decide +kernel

private theorem ok_root_2_1_4_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.l T5_4.r.r suffix3440 = some suffix3453 := by decide +kernel

private theorem ok_root_2_1_4_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.r T5_4.r.l suffix3453 = some suffix3473 := by decide +kernel

private theorem ok_root_2_1_4_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.r T5_4.r.r suffix3473 = some suffix3502 := by decide +kernel

private theorem ok_root_2_1_4_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.l T5_4.r.l suffix3502 = some suffix3503 := by decide +kernel

private theorem ok_root_2_1_4_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.l T5_4.r.r suffix3503 = some suffix3504 := by decide +kernel

private theorem ok_root_2_1_4_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.r T5_4.r.l suffix3504 = some suffix3505 := by decide +kernel

private theorem ok_root_2_1_4_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.r T5_4.r.r suffix3505 = some suffix3512 := by decide +kernel

private theorem ok_root_2_1_4_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.l T5_4.r.l suffix3512 = some suffix3513 := by decide +kernel

private theorem ok_root_2_1_4_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.l T5_4.r.r suffix3513 = some suffix3542 := by decide +kernel

private theorem ok_root_2_1_4_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.r T5_4.r.l suffix3542 = some suffix3564 := by decide +kernel

private theorem ok_root_2_1_4_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.r T5_4.r.r suffix3564 = some suffix3597 := by decide +kernel

private theorem ok_root_2_1_4_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.l T5_4.r.l suffix3597 = some suffix3598 := by decide +kernel

private theorem ok_root_2_1_4_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.l T5_4.r.r suffix3598 = some suffix3605 := by decide +kernel

private theorem ok_root_2_1_4_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.r T5_4.r.l suffix3605 = some suffix3606 := by decide +kernel

private theorem ok_root_2_1_4_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.r T5_4.r.r suffix3606 = some suffix3631 := by decide +kernel

private theorem ok_root_2_1_4_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.l T5_4.r.l suffix3631 = some suffix3632 := by decide +kernel

private theorem ok_root_2_1_4_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.l T5_4.r.r suffix3632 = some suffix3646 := by decide +kernel

private theorem ok_root_2_1_4_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.r T5_4.r.l suffix3646 = some suffix3677 := by decide +kernel

private theorem ok_root_2_1_4_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.r T5_4.r.r suffix3677 = some suffix3710 := by decide +kernel

private theorem ok_root_2_1_4_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.l T5_4.r.l suffix3710 = some suffix3711 := by decide +kernel

private theorem ok_root_2_1_4_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.l T5_4.r.r suffix3711 = some suffix3712 := by decide +kernel

private theorem ok_root_2_1_4_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.r T5_4.r.l suffix3712 = some suffix3720 := by decide +kernel

private theorem ok_root_2_1_4_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.r T5_4.r.r suffix3720 = some suffix3744 := by decide +kernel

private theorem ok_root_2_1_4_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.l T5_4.r.l suffix3744 = some suffix3745 := by decide +kernel

private theorem ok_root_2_1_4_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.l T5_4.r.r suffix3745 = some suffix3775 := by decide +kernel

private theorem ok_root_2_1_4_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.r T5_4.r.l suffix3775 = some suffix3808 := by decide +kernel

private theorem ok_root_2_1_4_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.r T5_4.r.r suffix3808 = some suffix3841 := by decide +kernel

private theorem ok_root_2_1_4_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.l T5_4.r.l suffix3841 = some suffix3842 := by decide +kernel

private theorem ok_root_2_1_4_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.l T5_4.r.r suffix3842 = some suffix3855 := by decide +kernel

private theorem ok_root_2_1_4_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.r T5_4.r.l suffix3855 = some suffix3869 := by decide +kernel

private theorem ok_root_2_1_4_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.r T5_4.r.r suffix3869 = some suffix3902 := by decide +kernel

private theorem ok_root_2_1_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.r T4_1.r T5_4.r suffix3438 = some suffix3902 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_9.l T3_2.r T4_1.r T5_4.r suffix3439 = some suffix3902
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3631)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3512)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3440)
            · exact ok_root_2_1_4_b7_b0
            · exact ok_root_2_1_4_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
            · exact ok_root_2_1_4_b7_b2
            · exact ok_root_2_1_4_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
            · exact ok_root_2_1_4_b7_b4
            · exact ok_root_2_1_4_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
            · exact ok_root_2_1_4_b7_b6
            · exact ok_root_2_1_4_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3513)
            · exact ok_root_2_1_4_b7_b8
            · exact ok_root_2_1_4_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3564)
            · exact ok_root_2_1_4_b7_b10
            · exact ok_root_2_1_4_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3598)
            · exact ok_root_2_1_4_b7_b12
            · exact ok_root_2_1_4_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3606)
            · exact ok_root_2_1_4_b7_b14
            · exact ok_root_2_1_4_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3744)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3632)
            · exact ok_root_2_1_4_b7_b16
            · exact ok_root_2_1_4_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3677)
            · exact ok_root_2_1_4_b7_b18
            · exact ok_root_2_1_4_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3711)
            · exact ok_root_2_1_4_b7_b20
            · exact ok_root_2_1_4_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3720)
            · exact ok_root_2_1_4_b7_b22
            · exact ok_root_2_1_4_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3841)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3745)
            · exact ok_root_2_1_4_b7_b24
            · exact ok_root_2_1_4_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3808)
            · exact ok_root_2_1_4_b7_b26
            · exact ok_root_2_1_4_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3842)
            · exact ok_root_2_1_4_b7_b28
            · exact ok_root_2_1_4_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
            · exact ok_root_2_1_4_b7_b30
            · exact ok_root_2_1_4_b7_b31

private theorem ok_root_2_1_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_4.l.v) T1_0.l T2_9.r T3_2.l T4_1.l T5_4.l suffix3902 = some suffix3902 := by decide +kernel

private theorem ok_root_2_1_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_4.r.v) T1_0.l T2_9.r T3_2.l T4_1.l T5_4.r suffix3902 = some suffix3903 := by decide +kernel

private theorem ok_root_2_1_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_4.l.v) T1_0.l T2_9.r T3_2.l T4_1.r T5_4.l suffix3903 = some suffix3904 := by decide +kernel

private theorem ok_root_2_1_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_4.r.v) T1_0.l T2_9.r T3_2.l T4_1.r T5_4.r suffix3904 = some suffix3989 := by decide +kernel

private theorem ok_root_2_1_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_4.l.v) T1_0.l T2_9.r T3_2.r T4_1.l T5_4.l suffix3989 = some suffix3989 := by decide +kernel

private theorem ok_root_2_1_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_4.r.v) T1_0.l T2_9.r T3_2.r T4_1.l T5_4.r suffix3989 = some suffix3990 := by decide +kernel

private theorem ok_root_2_1_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_4.l.v) T1_0.l T2_9.r T3_2.r T4_1.r T5_4.l suffix3990 = some suffix3991 := by decide +kernel

private theorem ok_root_2_1_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_4.r.v) T1_0.l T2_9.r T3_2.r T4_1.r T5_4.r suffix3991 = some suffix4119 := by decide +kernel

private theorem ok_root_2_1_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_4.l.v) T1_0.r T2_9.l T3_2.l T4_1.l T5_4.l suffix4119 = some suffix4120 := by decide +kernel

private theorem ok_root_2_1_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_4.r.v) T1_0.r T2_9.l T3_2.l T4_1.l T5_4.r suffix4120 = some suffix4121 := by decide +kernel

private theorem ok_root_2_1_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_4.l.v) T1_0.r T2_9.l T3_2.l T4_1.r T5_4.l suffix4121 = some suffix4126 := by decide +kernel

private theorem ok_root_2_1_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_4.r.v) T1_0.r T2_9.l T3_2.l T4_1.r T5_4.r suffix4126 = some suffix4223 := by decide +kernel

private theorem ok_root_2_1_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_4.l.v) T1_0.r T2_9.l T3_2.r T4_1.l T5_4.l suffix4223 = some suffix4223 := by decide +kernel

private theorem ok_root_2_1_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_4.r.v) T1_0.r T2_9.l T3_2.r T4_1.l T5_4.r suffix4223 = some suffix4224 := by decide +kernel

private theorem ok_root_2_1_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_4.l.v) T1_0.r T2_9.l T3_2.r T4_1.r T5_4.l suffix4224 = some suffix4225 := by decide +kernel

private theorem ok_root_2_1_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_4.r.v) T1_0.r T2_9.l T3_2.r T4_1.r T5_4.r suffix4225 = some suffix4378 := by decide +kernel

private theorem ok_root_2_1_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_4.l.v) T1_0.r T2_9.r T3_2.l T4_1.l T5_4.l suffix4378 = some suffix4378 := by decide +kernel

private theorem ok_root_2_1_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_4.r.v) T1_0.r T2_9.r T3_2.l T4_1.l T5_4.r suffix4378 = some suffix4379 := by decide +kernel

private theorem ok_root_2_1_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_4.l.v) T1_0.r T2_9.r T3_2.l T4_1.r T5_4.l suffix4379 = some suffix4380 := by decide +kernel

private theorem ok_root_2_1_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_4.r.v) T1_0.r T2_9.r T3_2.l T4_1.r T5_4.r suffix4380 = some suffix4416 := by decide +kernel

private theorem ok_root_2_1_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_4.l.v) T1_0.r T2_9.r T3_2.r T4_1.l T5_4.l suffix4416 = some suffix4416 := by decide +kernel

private theorem ok_root_2_1_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_4.r.v) T1_0.r T2_9.r T3_2.r T4_1.l T5_4.r suffix4416 = some suffix4417 := by decide +kernel

private theorem ok_root_2_1_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_4.l.v) T1_0.r T2_9.r T3_2.r T4_1.r T5_4.l suffix4417 = some suffix4418 := by decide +kernel

private theorem ok_root_2_1_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_4.r.v) T1_0.r T2_9.r T3_2.r T4_1.r T5_4.r suffix4418 = some suffix4499 := by decide +kernel

private theorem ok_root_2_1_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_2.v).add T4_1.v).add T5_4.v) T1_0 T2_9 T3_2 T4_1 T5_4 suffix3147 = some suffix4499 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_2 T4_1 T5_4 suffix3148 = some suffix4499
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4119)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3902)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
            · exact ok_root_2_1_4_b0
            · exact ok_root_2_1_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3185)
            · exact ok_root_2_1_4_b2
            · exact ok_root_2_1_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3430)
            · exact ok_root_2_1_4_b4
            · exact ok_root_2_1_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
            · exact ok_root_2_1_4_b6
            · exact ok_root_2_1_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3989)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3902)
            · exact ok_root_2_1_4_b8
            · exact ok_root_2_1_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3904)
            · exact ok_root_2_1_4_b10
            · exact ok_root_2_1_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3989)
            · exact ok_root_2_1_4_b12
            · exact ok_root_2_1_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3991)
            · exact ok_root_2_1_4_b14
            · exact ok_root_2_1_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4378)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4223)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4121)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4120)
            · exact ok_root_2_1_4_b16
            · exact ok_root_2_1_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4126)
            · exact ok_root_2_1_4_b18
            · exact ok_root_2_1_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4223)
            · exact ok_root_2_1_4_b20
            · exact ok_root_2_1_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4225)
            · exact ok_root_2_1_4_b22
            · exact ok_root_2_1_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4416)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4378)
            · exact ok_root_2_1_4_b24
            · exact ok_root_2_1_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4380)
            · exact ok_root_2_1_4_b26
            · exact ok_root_2_1_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4416)
            · exact ok_root_2_1_4_b28
            · exact ok_root_2_1_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4418)
            · exact ok_root_2_1_4_b30
            · exact ok_root_2_1_4_b31

private theorem ok_root_2_1_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.l T3_2.l T4_1.l T5_5.l suffix4500 = some suffix4501 := by decide +kernel

private theorem ok_root_2_1_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.l T3_2.l T4_1.l T5_5.r suffix4501 = some suffix4501 := by decide +kernel

private theorem ok_root_2_1_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.l T3_2.l T4_1.r T5_5.l suffix4501 = some suffix4588 := by decide +kernel

private theorem ok_root_2_1_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.l T3_2.l T4_1.r T5_5.r suffix4588 = some suffix4589 := by decide +kernel

private theorem ok_root_2_1_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.l T3_2.r T4_1.l T5_5.l suffix4589 = some suffix4592 := by decide +kernel

private theorem ok_root_2_1_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.l T3_2.r T4_1.l T5_5.r suffix4592 = some suffix4592 := by decide +kernel

private theorem ok_root_2_1_5_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.l T5_5.l.l suffix4593 = some suffix4594 := by decide +kernel

private theorem ok_root_2_1_5_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.l T5_5.l.r suffix4594 = some suffix4594 := by decide +kernel

private theorem ok_root_2_1_5_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.r T5_5.l.l suffix4594 = some suffix4609 := by decide +kernel

private theorem ok_root_2_1_5_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.r T5_5.l.r suffix4609 = some suffix4610 := by decide +kernel

private theorem ok_root_2_1_5_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.l T5_5.l.l suffix4610 = some suffix4611 := by decide +kernel

private theorem ok_root_2_1_5_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.l T5_5.l.r suffix4611 = some suffix4611 := by decide +kernel

private theorem ok_root_2_1_5_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.r T5_5.l.l suffix4611 = some suffix4612 := by decide +kernel

private theorem ok_root_2_1_5_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.r T5_5.l.r suffix4612 = some suffix4613 := by decide +kernel

private theorem ok_root_2_1_5_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.l T5_5.l.l suffix4613 = some suffix4630 := by decide +kernel

private theorem ok_root_2_1_5_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.l T5_5.l.r suffix4630 = some suffix4631 := by decide +kernel

private theorem ok_root_2_1_5_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.r T5_5.l.l suffix4631 = some suffix4664 := by decide +kernel

private theorem ok_root_2_1_5_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.r T5_5.l.r suffix4664 = some suffix4665 := by decide +kernel

private theorem ok_root_2_1_5_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.l T5_5.l.l suffix4665 = some suffix4671 := by decide +kernel

private theorem ok_root_2_1_5_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.l T5_5.l.r suffix4671 = some suffix4672 := by decide +kernel

private theorem ok_root_2_1_5_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.r T5_5.l.l suffix4672 = some suffix4699 := by decide +kernel

private theorem ok_root_2_1_5_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.r T5_5.l.r suffix4699 = some suffix4700 := by decide +kernel

private theorem ok_root_2_1_5_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.l T5_5.l.l suffix4700 = some suffix4701 := by decide +kernel

private theorem ok_root_2_1_5_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.l T5_5.l.r suffix4701 = some suffix4701 := by decide +kernel

private theorem ok_root_2_1_5_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.r T5_5.l.l suffix4701 = some suffix4726 := by decide +kernel

private theorem ok_root_2_1_5_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.r T5_5.l.r suffix4726 = some suffix4727 := by decide +kernel

private theorem ok_root_2_1_5_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.l T5_5.l.l suffix4727 = some suffix4728 := by decide +kernel

private theorem ok_root_2_1_5_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.l T5_5.l.r suffix4728 = some suffix4728 := by decide +kernel

private theorem ok_root_2_1_5_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.r T5_5.l.l suffix4728 = some suffix4744 := by decide +kernel

private theorem ok_root_2_1_5_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.r T5_5.l.r suffix4744 = some suffix4745 := by decide +kernel

private theorem ok_root_2_1_5_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.l T5_5.l.l suffix4745 = some suffix4770 := by decide +kernel

private theorem ok_root_2_1_5_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.l T5_5.l.r suffix4770 = some suffix4771 := by decide +kernel

private theorem ok_root_2_1_5_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.r T5_5.l.l suffix4771 = some suffix4804 := by decide +kernel

private theorem ok_root_2_1_5_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.r T5_5.l.r suffix4804 = some suffix4831 := by decide +kernel

private theorem ok_root_2_1_5_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.l T5_5.l.l suffix4831 = some suffix4845 := by decide +kernel

private theorem ok_root_2_1_5_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.l T5_5.l.r suffix4845 = some suffix4846 := by decide +kernel

private theorem ok_root_2_1_5_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.r T5_5.l.l suffix4846 = some suffix4879 := by decide +kernel

private theorem ok_root_2_1_5_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.r T5_5.l.r suffix4879 = some suffix4899 := by decide +kernel

private theorem ok_root_2_1_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.l T3_2.r T4_1.r T5_5.l suffix4592 = some suffix4899 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_9.l T3_2.r T4_1.r T5_5.l suffix4593 = some suffix4899
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4700)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4613)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4610)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4594)
            · exact ok_root_2_1_5_b6_b0
            · exact ok_root_2_1_5_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4609)
            · exact ok_root_2_1_5_b6_b2
            · exact ok_root_2_1_5_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4611)
            · exact ok_root_2_1_5_b6_b4
            · exact ok_root_2_1_5_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4612)
            · exact ok_root_2_1_5_b6_b6
            · exact ok_root_2_1_5_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4630)
            · exact ok_root_2_1_5_b6_b8
            · exact ok_root_2_1_5_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4664)
            · exact ok_root_2_1_5_b6_b10
            · exact ok_root_2_1_5_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4671)
            · exact ok_root_2_1_5_b6_b12
            · exact ok_root_2_1_5_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4699)
            · exact ok_root_2_1_5_b6_b14
            · exact ok_root_2_1_5_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4745)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4701)
            · exact ok_root_2_1_5_b6_b16
            · exact ok_root_2_1_5_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4726)
            · exact ok_root_2_1_5_b6_b18
            · exact ok_root_2_1_5_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4728)
            · exact ok_root_2_1_5_b6_b20
            · exact ok_root_2_1_5_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4744)
            · exact ok_root_2_1_5_b6_b22
            · exact ok_root_2_1_5_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4831)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4770)
            · exact ok_root_2_1_5_b6_b24
            · exact ok_root_2_1_5_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4804)
            · exact ok_root_2_1_5_b6_b26
            · exact ok_root_2_1_5_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4845)
            · exact ok_root_2_1_5_b6_b28
            · exact ok_root_2_1_5_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4879)
            · exact ok_root_2_1_5_b6_b30
            · exact ok_root_2_1_5_b6_b31

private theorem ok_root_2_1_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.l T3_2.r T4_1.r T5_5.r suffix4899 = some suffix4904 := by decide +kernel

private theorem ok_root_2_1_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.l T4_1.l T5_5.l suffix4904 = some suffix4905 := by decide +kernel

private theorem ok_root_2_1_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.l T4_1.l T5_5.r suffix4905 = some suffix4905 := by decide +kernel

private theorem ok_root_2_1_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.l T4_1.r T5_5.l suffix4905 = some suffix5000 := by decide +kernel

private theorem ok_root_2_1_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.l T4_1.r T5_5.r suffix5000 = some suffix5001 := by decide +kernel

private theorem ok_root_2_1_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.r T4_1.l T5_5.l suffix5001 = some suffix5002 := by decide +kernel

private theorem ok_root_2_1_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.r T4_1.l T5_5.r suffix5002 = some suffix5003 := by decide +kernel

private theorem ok_root_2_1_5_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.l suffix5004 = some suffix5005 := by decide +kernel

private theorem ok_root_2_1_5_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.r suffix5005 = some suffix5006 := by decide +kernel

private theorem ok_root_2_1_5_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.l suffix5006 = some suffix5039 := by decide +kernel

private theorem ok_root_2_1_5_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.r suffix5039 = some suffix5072 := by decide +kernel

private theorem ok_root_2_1_5_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.l suffix5072 = some suffix5073 := by decide +kernel

private theorem ok_root_2_1_5_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.r suffix5073 = some suffix5074 := by decide +kernel

private theorem ok_root_2_1_5_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.l suffix5074 = some suffix5105 := by decide +kernel

private theorem ok_root_2_1_5_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.r suffix5105 = some suffix5134 := by decide +kernel

private theorem ok_root_2_1_5_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.l suffix5134 = some suffix5135 := by decide +kernel

private theorem ok_root_2_1_5_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.r suffix5135 = some suffix5136 := by decide +kernel

private theorem ok_root_2_1_5_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.l suffix5136 = some suffix5137 := by decide +kernel

private theorem ok_root_2_1_5_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.r suffix5137 = some suffix5138 := by decide +kernel

private theorem ok_root_2_1_5_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.l suffix5138 = some suffix5139 := by decide +kernel

private theorem ok_root_2_1_5_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.r suffix5139 = some suffix5140 := by decide +kernel

private theorem ok_root_2_1_5_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.l suffix5140 = some suffix5141 := by decide +kernel

private theorem ok_root_2_1_5_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.r suffix5141 = some suffix5142 := by decide +kernel

private theorem ok_root_2_1_5_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.l suffix5142 = some suffix5143 := by decide +kernel

private theorem ok_root_2_1_5_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.r suffix5143 = some suffix5144 := by decide +kernel

private theorem ok_root_2_1_5_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.l suffix5144 = some suffix5177 := by decide +kernel

private theorem ok_root_2_1_5_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.r suffix5177 = some suffix5210 := by decide +kernel

private theorem ok_root_2_1_5_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.l suffix5210 = some suffix5211 := by decide +kernel

private theorem ok_root_2_1_5_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.r suffix5211 = some suffix5212 := by decide +kernel

private theorem ok_root_2_1_5_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.l suffix5212 = some suffix5245 := by decide +kernel

private theorem ok_root_2_1_5_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.r suffix5245 = some suffix5278 := by decide +kernel

private theorem ok_root_2_1_5_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.l suffix5278 = some suffix5279 := by decide +kernel

private theorem ok_root_2_1_5_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.r suffix5279 = some suffix5280 := by decide +kernel

private theorem ok_root_2_1_5_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.l suffix5280 = some suffix5313 := by decide +kernel

private theorem ok_root_2_1_5_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.r suffix5313 = some suffix5346 := by decide +kernel

private theorem ok_root_2_1_5_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.l suffix5346 = some suffix5347 := by decide +kernel

private theorem ok_root_2_1_5_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.r suffix5347 = some suffix5348 := by decide +kernel

private theorem ok_root_2_1_5_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.l suffix5348 = some suffix5379 := by decide +kernel

private theorem ok_root_2_1_5_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.r suffix5379 = some suffix5412 := by decide +kernel

private theorem ok_root_2_1_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.r T4_1.r T5_5.l suffix5003 = some suffix5412 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_9.r T3_2.r T4_1.r T5_5.l suffix5004 = some suffix5412
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5142)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5134)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5072)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5005)
            · exact ok_root_2_1_5_b14_b0
            · exact ok_root_2_1_5_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5039)
            · exact ok_root_2_1_5_b14_b2
            · exact ok_root_2_1_5_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5073)
            · exact ok_root_2_1_5_b14_b4
            · exact ok_root_2_1_5_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5105)
            · exact ok_root_2_1_5_b14_b6
            · exact ok_root_2_1_5_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5135)
            · exact ok_root_2_1_5_b14_b8
            · exact ok_root_2_1_5_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5137)
            · exact ok_root_2_1_5_b14_b10
            · exact ok_root_2_1_5_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5139)
            · exact ok_root_2_1_5_b14_b12
            · exact ok_root_2_1_5_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5141)
            · exact ok_root_2_1_5_b14_b14
            · exact ok_root_2_1_5_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5278)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5143)
            · exact ok_root_2_1_5_b14_b16
            · exact ok_root_2_1_5_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5177)
            · exact ok_root_2_1_5_b14_b18
            · exact ok_root_2_1_5_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
            · exact ok_root_2_1_5_b14_b20
            · exact ok_root_2_1_5_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5245)
            · exact ok_root_2_1_5_b14_b22
            · exact ok_root_2_1_5_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5279)
            · exact ok_root_2_1_5_b14_b24
            · exact ok_root_2_1_5_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
            · exact ok_root_2_1_5_b14_b26
            · exact ok_root_2_1_5_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
            · exact ok_root_2_1_5_b14_b28
            · exact ok_root_2_1_5_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5379)
            · exact ok_root_2_1_5_b14_b30
            · exact ok_root_2_1_5_b14_b31

private theorem ok_root_2_1_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.r T4_1.r T5_5.r suffix5412 = some suffix5433 := by decide +kernel

private theorem ok_root_2_1_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.l T4_1.l T5_5.l suffix5433 = some suffix5433 := by decide +kernel

private theorem ok_root_2_1_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.l T4_1.l T5_5.r suffix5433 = some suffix5433 := by decide +kernel

private theorem ok_root_2_1_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.l T4_1.r T5_5.l suffix5433 = some suffix5467 := by decide +kernel

private theorem ok_root_2_1_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.l T4_1.r T5_5.r suffix5467 = some suffix5467 := by decide +kernel

private theorem ok_root_2_1_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.r T4_1.l T5_5.l suffix5467 = some suffix5467 := by decide +kernel

private theorem ok_root_2_1_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.r T4_1.l T5_5.r suffix5467 = some suffix5467 := by decide +kernel

private theorem ok_root_2_1_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.r T4_1.r T5_5.l suffix5467 = some suffix5593 := by decide +kernel

private theorem ok_root_2_1_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.r T4_1.r T5_5.r suffix5593 = some suffix5594 := by decide +kernel

private theorem ok_root_2_1_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.l T4_1.l T5_5.l suffix5594 = some suffix5595 := by decide +kernel

private theorem ok_root_2_1_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.l T4_1.l T5_5.r suffix5595 = some suffix5595 := by decide +kernel

private theorem ok_root_2_1_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.l T4_1.r T5_5.l suffix5595 = some suffix5666 := by decide +kernel

private theorem ok_root_2_1_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.l T4_1.r T5_5.r suffix5666 = some suffix5667 := by decide +kernel

private theorem ok_root_2_1_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.r T4_1.l T5_5.l suffix5667 = some suffix5668 := by decide +kernel

private theorem ok_root_2_1_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.r T4_1.l T5_5.r suffix5668 = some suffix5668 := by decide +kernel

private theorem ok_root_2_1_5_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.l suffix5669 = some suffix5670 := by decide +kernel

private theorem ok_root_2_1_5_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.r suffix5670 = some suffix5671 := by decide +kernel

private theorem ok_root_2_1_5_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.l suffix5671 = some suffix5704 := by decide +kernel

private theorem ok_root_2_1_5_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.r suffix5704 = some suffix5735 := by decide +kernel

private theorem ok_root_2_1_5_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.l suffix5735 = some suffix5736 := by decide +kernel

private theorem ok_root_2_1_5_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.r suffix5736 = some suffix5737 := by decide +kernel

private theorem ok_root_2_1_5_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.l suffix5737 = some suffix5770 := by decide +kernel

private theorem ok_root_2_1_5_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.r suffix5770 = some suffix5803 := by decide +kernel

private theorem ok_root_2_1_5_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.l suffix5803 = some suffix5804 := by decide +kernel

private theorem ok_root_2_1_5_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.r suffix5804 = some suffix5805 := by decide +kernel

private theorem ok_root_2_1_5_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.l suffix5805 = some suffix5836 := by decide +kernel

private theorem ok_root_2_1_5_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.r suffix5836 = some suffix5861 := by decide +kernel

private theorem ok_root_2_1_5_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.l suffix5861 = some suffix5862 := by decide +kernel

private theorem ok_root_2_1_5_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.r suffix5862 = some suffix5863 := by decide +kernel

private theorem ok_root_2_1_5_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.l suffix5863 = some suffix5896 := by decide +kernel

private theorem ok_root_2_1_5_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.r suffix5896 = some suffix5929 := by decide +kernel

private theorem ok_root_2_1_5_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.l suffix5929 = some suffix5930 := by decide +kernel

private theorem ok_root_2_1_5_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.r suffix5930 = some suffix5930 := by decide +kernel

private theorem ok_root_2_1_5_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.l suffix5930 = some suffix5931 := by decide +kernel

private theorem ok_root_2_1_5_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.r suffix5931 = some suffix5932 := by decide +kernel

private theorem ok_root_2_1_5_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.l suffix5932 = some suffix5933 := by decide +kernel

private theorem ok_root_2_1_5_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.r suffix5933 = some suffix5933 := by decide +kernel

private theorem ok_root_2_1_5_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.l suffix5933 = some suffix5934 := by decide +kernel

private theorem ok_root_2_1_5_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.r suffix5934 = some suffix5935 := by decide +kernel

private theorem ok_root_2_1_5_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.l suffix5935 = some suffix5935 := by decide +kernel

private theorem ok_root_2_1_5_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.r suffix5935 = some suffix5935 := by decide +kernel

private theorem ok_root_2_1_5_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.l suffix5935 = some suffix5936 := by decide +kernel

private theorem ok_root_2_1_5_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.r suffix5936 = some suffix5937 := by decide +kernel

private theorem ok_root_2_1_5_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.l suffix5937 = some suffix5937 := by decide +kernel

private theorem ok_root_2_1_5_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.r suffix5937 = some suffix5937 := by decide +kernel

private theorem ok_root_2_1_5_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.l suffix5937 = some suffix5938 := by decide +kernel

private theorem ok_root_2_1_5_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.r suffix5938 = some suffix5939 := by decide +kernel

private theorem ok_root_2_1_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.r T4_1.r T5_5.l suffix5668 = some suffix5939 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_2.r T4_1.r T5_5.l suffix5669 = some suffix5939
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5929)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5803)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5670)
            · exact ok_root_2_1_5_b30_b0
            · exact ok_root_2_1_5_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5704)
            · exact ok_root_2_1_5_b30_b2
            · exact ok_root_2_1_5_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5736)
            · exact ok_root_2_1_5_b30_b4
            · exact ok_root_2_1_5_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5770)
            · exact ok_root_2_1_5_b30_b6
            · exact ok_root_2_1_5_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5861)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5804)
            · exact ok_root_2_1_5_b30_b8
            · exact ok_root_2_1_5_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5836)
            · exact ok_root_2_1_5_b30_b10
            · exact ok_root_2_1_5_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5862)
            · exact ok_root_2_1_5_b30_b12
            · exact ok_root_2_1_5_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5896)
            · exact ok_root_2_1_5_b30_b14
            · exact ok_root_2_1_5_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5935)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5930)
            · exact ok_root_2_1_5_b30_b16
            · exact ok_root_2_1_5_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5931)
            · exact ok_root_2_1_5_b30_b18
            · exact ok_root_2_1_5_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5933)
            · exact ok_root_2_1_5_b30_b20
            · exact ok_root_2_1_5_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5934)
            · exact ok_root_2_1_5_b30_b22
            · exact ok_root_2_1_5_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5937)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5935)
            · exact ok_root_2_1_5_b30_b24
            · exact ok_root_2_1_5_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5936)
            · exact ok_root_2_1_5_b30_b26
            · exact ok_root_2_1_5_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5937)
            · exact ok_root_2_1_5_b30_b28
            · exact ok_root_2_1_5_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5938)
            · exact ok_root_2_1_5_b30_b30
            · exact ok_root_2_1_5_b30_b31

private theorem ok_root_2_1_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.r T4_1.r T5_5.r suffix5939 = some suffix5951 := by decide +kernel

private theorem ok_root_2_1_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_2.v).add T4_1.v).add T5_5.v) T1_0 T2_9 T3_2 T4_1 T5_5 suffix4499 = some suffix5951 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_2 T4_1 T5_5 suffix4500 = some suffix5951
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5433)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4589)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4501)
            · exact ok_root_2_1_5_b0
            · exact ok_root_2_1_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4588)
            · exact ok_root_2_1_5_b2
            · exact ok_root_2_1_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4592)
            · exact ok_root_2_1_5_b4
            · exact ok_root_2_1_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4899)
            · exact ok_root_2_1_5_b6
            · exact ok_root_2_1_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5001)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4905)
            · exact ok_root_2_1_5_b8
            · exact ok_root_2_1_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5000)
            · exact ok_root_2_1_5_b10
            · exact ok_root_2_1_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5002)
            · exact ok_root_2_1_5_b12
            · exact ok_root_2_1_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
            · exact ok_root_2_1_5_b14
            · exact ok_root_2_1_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5594)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5467)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5433)
            · exact ok_root_2_1_5_b16
            · exact ok_root_2_1_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5467)
            · exact ok_root_2_1_5_b18
            · exact ok_root_2_1_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5467)
            · exact ok_root_2_1_5_b20
            · exact ok_root_2_1_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5593)
            · exact ok_root_2_1_5_b22
            · exact ok_root_2_1_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5667)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5595)
            · exact ok_root_2_1_5_b24
            · exact ok_root_2_1_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5666)
            · exact ok_root_2_1_5_b26
            · exact ok_root_2_1_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5668)
            · exact ok_root_2_1_5_b28
            · exact ok_root_2_1_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5939)
            · exact ok_root_2_1_5_b30
            · exact ok_root_2_1_5_b31

private theorem ok_root_2_1_6 : run_root_2_1 T5_6 suffix5951 = some suffix5953 := by decide +kernel

private theorem ok_root_2_1_7 : run_root_2_1 T5_7 suffix5953 = some suffix5953 := by decide +kernel

private theorem ok_root_2_1_8 : run_root_2_1 T5_8 suffix5953 = some suffix5953 := by decide +kernel

private theorem ok_root_2_1_9 : run_root_2_1 T5_9 suffix5953 = some suffix5953 := by decide +kernel

private theorem ok_root_2_1_10 : run_root_2_1 T5_10 suffix5953 = some suffix5953 := by decide +kernel

private theorem ok_root_2_1_11 : run_root_2_1 T5_11 suffix5953 = some suffix5953 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix3146 = some suffix5953 := by
  have h12 : allH [] run_root_2_1 suffix5953 = some suffix5953 := rfl
  have h11 := prepend (f := run_root_2_1) ok_root_2_1_11 h12
  have h10 := prepend (f := run_root_2_1) ok_root_2_1_10 h11
  have h9 := prepend (f := run_root_2_1) ok_root_2_1_9 h10
  have h8 := prepend (f := run_root_2_1) ok_root_2_1_8 h9
  have h7 := prepend (f := run_root_2_1) ok_root_2_1_7 h8
  have h6 := prepend (f := run_root_2_1) ok_root_2_1_6 h7
  have h5 := prepend (f := run_root_2_1) ok_root_2_1_5 h6
  have h4 := prepend (f := run_root_2_1) ok_root_2_1_4 h5
  have h3 := prepend (f := run_root_2_1) ok_root_2_1_3 h4
  have h2 := prepend (f := run_root_2_1) ok_root_2_1_2 h3
  have h1 := prepend (f := run_root_2_1) ok_root_2_1_1 h2
  have h0 := prepend (f := run_root_2_1) ok_root_2_1_0 h1
  exact h0

private noncomputable def run_root_2_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_2.v).add T4_2.v).add v.v) T1_0 T2_9 T3_2 T4_2 v

private theorem ok_root_2_2_0 : run_root_2_2 T5_0 suffix5953 = some suffix5953 := by decide +kernel

private theorem ok_root_2_2_1 : run_root_2_2 T5_1 suffix5953 = some suffix5953 := by decide +kernel

private theorem ok_root_2_2_2 : run_root_2_2 T5_2 suffix5953 = some suffix5953 := by decide +kernel

private theorem ok_root_2_2_3 : run_root_2_2 T5_3 suffix5953 = some suffix5954 := by decide +kernel

private theorem ok_root_2_2_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.l T4_2.l T5_4.l suffix5955 = some suffix5964 := by decide +kernel

private theorem ok_root_2_2_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.l T4_2.l T5_4.r suffix5964 = some suffix6087 := by decide +kernel

private theorem ok_root_2_2_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.l T4_2.r T5_4.l suffix6087 = some suffix6088 := by decide +kernel

private theorem ok_root_2_2_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.l T4_2.r T5_4.r suffix6088 = some suffix6089 := by decide +kernel

private theorem ok_root_2_2_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.r T4_2.l T5_4.l suffix6089 = some suffix6094 := by decide +kernel

private theorem ok_root_2_2_4_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_2.l.l T5_4.r.l suffix6095 = some suffix6096 := by decide +kernel

private theorem ok_root_2_2_4_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_2.l.l T5_4.r.r suffix6096 = some suffix6118 := by decide +kernel

private theorem ok_root_2_2_4_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_2.l.r T5_4.r.l suffix6118 = some suffix6119 := by decide +kernel

private theorem ok_root_2_2_4_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_2.l.r T5_4.r.r suffix6119 = some suffix6120 := by decide +kernel

private theorem ok_root_2_2_4_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_2.l.l T5_4.r.l suffix6120 = some suffix6121 := by decide +kernel

private theorem ok_root_2_2_4_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_2.l.l T5_4.r.r suffix6121 = some suffix6127 := by decide +kernel

private theorem ok_root_2_2_4_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_2.l.r T5_4.r.l suffix6127 = some suffix6127 := by decide +kernel

private theorem ok_root_2_2_4_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_2.l.r T5_4.r.r suffix6127 = some suffix6128 := by decide +kernel

private theorem ok_root_2_2_4_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_2.l.l T5_4.r.l suffix6128 = some suffix6129 := by decide +kernel

private theorem ok_root_2_2_4_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_2.l.l T5_4.r.r suffix6129 = some suffix6162 := by decide +kernel

private theorem ok_root_2_2_4_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_2.l.r T5_4.r.l suffix6162 = some suffix6163 := by decide +kernel

private theorem ok_root_2_2_4_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_2.l.r T5_4.r.r suffix6163 = some suffix6164 := by decide +kernel

private theorem ok_root_2_2_4_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_2.l.l T5_4.r.l suffix6164 = some suffix6165 := by decide +kernel

private theorem ok_root_2_2_4_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_2.l.l T5_4.r.r suffix6165 = some suffix6187 := by decide +kernel

private theorem ok_root_2_2_4_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_2.l.r T5_4.r.l suffix6187 = some suffix6187 := by decide +kernel

private theorem ok_root_2_2_4_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_2.l.r T5_4.r.r suffix6187 = some suffix6188 := by decide +kernel

private theorem ok_root_2_2_4_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_2.l.l T5_4.r.l suffix6188 = some suffix6220 := by decide +kernel

private theorem ok_root_2_2_4_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_2.l.l T5_4.r.r suffix6220 = some suffix6253 := by decide +kernel

private theorem ok_root_2_2_4_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_2.l.r T5_4.r.l suffix6253 = some suffix6254 := by decide +kernel

private theorem ok_root_2_2_4_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_2.l.r T5_4.r.r suffix6254 = some suffix6255 := by decide +kernel

private theorem ok_root_2_2_4_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_2.l.l T5_4.r.l suffix6255 = some suffix6266 := by decide +kernel

private theorem ok_root_2_2_4_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_2.l.l T5_4.r.r suffix6266 = some suffix6295 := by decide +kernel

private theorem ok_root_2_2_4_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_2.l.r T5_4.r.l suffix6295 = some suffix6296 := by decide +kernel

private theorem ok_root_2_2_4_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_2.l.r T5_4.r.r suffix6296 = some suffix6312 := by decide +kernel

private theorem ok_root_2_2_4_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_2.l.l T5_4.r.l suffix6312 = some suffix6344 := by decide +kernel

private theorem ok_root_2_2_4_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_2.l.l T5_4.r.r suffix6344 = some suffix6377 := by decide +kernel

private theorem ok_root_2_2_4_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_2.l.r T5_4.r.l suffix6377 = some suffix6378 := by decide +kernel

private theorem ok_root_2_2_4_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_2.l.r T5_4.r.r suffix6378 = some suffix6411 := by decide +kernel

private theorem ok_root_2_2_4_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_2.l.l T5_4.r.l suffix6411 = some suffix6429 := by decide +kernel

private theorem ok_root_2_2_4_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_2.l.l T5_4.r.r suffix6429 = some suffix6462 := by decide +kernel

private theorem ok_root_2_2_4_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_2.l.r T5_4.r.l suffix6462 = some suffix6463 := by decide +kernel

private theorem ok_root_2_2_4_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_2.l.r T5_4.r.r suffix6463 = some suffix6490 := by decide +kernel

private theorem ok_root_2_2_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.r T4_2.l T5_4.r suffix6094 = some suffix6490 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_9.l T3_2.r T4_2.l T5_4.r suffix6095 = some suffix6490
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6188)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6128)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6096)
            · exact ok_root_2_2_4_b5_b0
            · exact ok_root_2_2_4_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6119)
            · exact ok_root_2_2_4_b5_b2
            · exact ok_root_2_2_4_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6121)
            · exact ok_root_2_2_4_b5_b4
            · exact ok_root_2_2_4_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6127)
            · exact ok_root_2_2_4_b5_b6
            · exact ok_root_2_2_4_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6129)
            · exact ok_root_2_2_4_b5_b8
            · exact ok_root_2_2_4_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6163)
            · exact ok_root_2_2_4_b5_b10
            · exact ok_root_2_2_4_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6165)
            · exact ok_root_2_2_4_b5_b12
            · exact ok_root_2_2_4_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6187)
            · exact ok_root_2_2_4_b5_b14
            · exact ok_root_2_2_4_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6312)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6220)
            · exact ok_root_2_2_4_b5_b16
            · exact ok_root_2_2_4_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6254)
            · exact ok_root_2_2_4_b5_b18
            · exact ok_root_2_2_4_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6266)
            · exact ok_root_2_2_4_b5_b20
            · exact ok_root_2_2_4_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6296)
            · exact ok_root_2_2_4_b5_b22
            · exact ok_root_2_2_4_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6411)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6344)
            · exact ok_root_2_2_4_b5_b24
            · exact ok_root_2_2_4_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6378)
            · exact ok_root_2_2_4_b5_b26
            · exact ok_root_2_2_4_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6429)
            · exact ok_root_2_2_4_b5_b28
            · exact ok_root_2_2_4_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6463)
            · exact ok_root_2_2_4_b5_b30
            · exact ok_root_2_2_4_b5_b31

private theorem ok_root_2_2_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.r T4_2.r T5_4.l suffix6490 = some suffix6490 := by decide +kernel

private theorem ok_root_2_2_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.r T4_2.r T5_4.r suffix6490 = some suffix6497 := by decide +kernel

private theorem ok_root_2_2_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.r T3_2.l T4_2.l T5_4.l suffix6497 = some suffix6498 := by decide +kernel

private theorem ok_root_2_2_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.r T3_2.l T4_2.l T5_4.r suffix6498 = some suffix6547 := by decide +kernel

private theorem ok_root_2_2_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.r T3_2.l T4_2.r T5_4.l suffix6547 = some suffix6547 := by decide +kernel

private theorem ok_root_2_2_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.r T3_2.l T4_2.r T5_4.r suffix6547 = some suffix6548 := by decide +kernel

private theorem ok_root_2_2_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.r T3_2.r T4_2.l T5_4.l suffix6548 = some suffix6549 := by decide +kernel

private theorem ok_root_2_2_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.r T3_2.r T4_2.l T5_4.r suffix6549 = some suffix6720 := by decide +kernel

private theorem ok_root_2_2_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.r T3_2.r T4_2.r T5_4.l suffix6720 = some suffix6720 := by decide +kernel

private theorem ok_root_2_2_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.r T3_2.r T4_2.r T5_4.r suffix6720 = some suffix6723 := by decide +kernel

private theorem ok_root_2_2_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.l T3_2.l T4_2.l T5_4.l suffix6723 = some suffix6724 := by decide +kernel

private theorem ok_root_2_2_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.l T3_2.l T4_2.l T5_4.r suffix6724 = some suffix6837 := by decide +kernel

private theorem ok_root_2_2_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.l T3_2.l T4_2.r T5_4.l suffix6837 = some suffix6838 := by decide +kernel

private theorem ok_root_2_2_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.l T3_2.l T4_2.r T5_4.r suffix6838 = some suffix6845 := by decide +kernel

private theorem ok_root_2_2_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.l T3_2.r T4_2.l T5_4.l suffix6845 = some suffix6846 := by decide +kernel

private theorem ok_root_2_2_4_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.l T5_4.r.l suffix6847 = some suffix6848 := by decide +kernel

private theorem ok_root_2_2_4_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.l T5_4.r.r suffix6848 = some suffix6881 := by decide +kernel

private theorem ok_root_2_2_4_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.r T5_4.r.l suffix6881 = some suffix6882 := by decide +kernel

private theorem ok_root_2_2_4_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.r T5_4.r.r suffix6882 = some suffix6883 := by decide +kernel

private theorem ok_root_2_2_4_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.l T5_4.r.l suffix6883 = some suffix6895 := by decide +kernel

private theorem ok_root_2_2_4_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.l T5_4.r.r suffix6895 = some suffix6924 := by decide +kernel

private theorem ok_root_2_2_4_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.r T5_4.r.l suffix6924 = some suffix6925 := by decide +kernel

private theorem ok_root_2_2_4_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.r T5_4.r.r suffix6925 = some suffix6956 := by decide +kernel

private theorem ok_root_2_2_4_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.l T5_4.r.l suffix6956 = some suffix6957 := by decide +kernel

private theorem ok_root_2_2_4_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.l T5_4.r.r suffix6957 = some suffix6990 := by decide +kernel

private theorem ok_root_2_2_4_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.r T5_4.r.l suffix6990 = some suffix6991 := by decide +kernel

private theorem ok_root_2_2_4_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.r T5_4.r.r suffix6991 = some suffix7024 := by decide +kernel

private theorem ok_root_2_2_4_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.l T5_4.r.l suffix7024 = some suffix7025 := by decide +kernel

private theorem ok_root_2_2_4_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.l T5_4.r.r suffix7025 = some suffix7058 := by decide +kernel

private theorem ok_root_2_2_4_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.r T5_4.r.l suffix7058 = some suffix7059 := by decide +kernel

private theorem ok_root_2_2_4_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.r T5_4.r.r suffix7059 = some suffix7092 := by decide +kernel

private theorem ok_root_2_2_4_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.l T5_4.r.l suffix7092 = some suffix7093 := by decide +kernel

private theorem ok_root_2_2_4_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.l T5_4.r.r suffix7093 = some suffix7094 := by decide +kernel

private theorem ok_root_2_2_4_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.r T5_4.r.l suffix7094 = some suffix7095 := by decide +kernel

private theorem ok_root_2_2_4_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.r T5_4.r.r suffix7095 = some suffix7096 := by decide +kernel

private theorem ok_root_2_2_4_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.l T5_4.r.l suffix7096 = some suffix7097 := by decide +kernel

private theorem ok_root_2_2_4_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.l T5_4.r.r suffix7097 = some suffix7098 := by decide +kernel

private theorem ok_root_2_2_4_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.r T5_4.r.l suffix7098 = some suffix7099 := by decide +kernel

private theorem ok_root_2_2_4_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.r T5_4.r.r suffix7099 = some suffix7100 := by decide +kernel

private theorem ok_root_2_2_4_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.l T5_4.r.l suffix7100 = some suffix7101 := by decide +kernel

private theorem ok_root_2_2_4_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.l T5_4.r.r suffix7101 = some suffix7134 := by decide +kernel

private theorem ok_root_2_2_4_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.r T5_4.r.l suffix7134 = some suffix7135 := by decide +kernel

private theorem ok_root_2_2_4_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.r T5_4.r.r suffix7135 = some suffix7168 := by decide +kernel

private theorem ok_root_2_2_4_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.l T5_4.r.l suffix7168 = some suffix7169 := by decide +kernel

private theorem ok_root_2_2_4_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.l T5_4.r.r suffix7169 = some suffix7198 := by decide +kernel

private theorem ok_root_2_2_4_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.r T5_4.r.l suffix7198 = some suffix7199 := by decide +kernel

private theorem ok_root_2_2_4_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.r T5_4.r.r suffix7199 = some suffix7232 := by decide +kernel

private theorem ok_root_2_2_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.l T3_2.r T4_2.l T5_4.r suffix6846 = some suffix7232 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.l T3_2.r T4_2.l T5_4.r suffix6847 = some suffix7232
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7092)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6956)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6883)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6848)
            · exact ok_root_2_2_4_b21_b0
            · exact ok_root_2_2_4_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6882)
            · exact ok_root_2_2_4_b21_b2
            · exact ok_root_2_2_4_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6895)
            · exact ok_root_2_2_4_b21_b4
            · exact ok_root_2_2_4_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6925)
            · exact ok_root_2_2_4_b21_b6
            · exact ok_root_2_2_4_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7024)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6957)
            · exact ok_root_2_2_4_b21_b8
            · exact ok_root_2_2_4_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6991)
            · exact ok_root_2_2_4_b21_b10
            · exact ok_root_2_2_4_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7025)
            · exact ok_root_2_2_4_b21_b12
            · exact ok_root_2_2_4_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7059)
            · exact ok_root_2_2_4_b21_b14
            · exact ok_root_2_2_4_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7100)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7096)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7093)
            · exact ok_root_2_2_4_b21_b16
            · exact ok_root_2_2_4_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7095)
            · exact ok_root_2_2_4_b21_b18
            · exact ok_root_2_2_4_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7097)
            · exact ok_root_2_2_4_b21_b20
            · exact ok_root_2_2_4_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7099)
            · exact ok_root_2_2_4_b21_b22
            · exact ok_root_2_2_4_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7101)
            · exact ok_root_2_2_4_b21_b24
            · exact ok_root_2_2_4_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7135)
            · exact ok_root_2_2_4_b21_b26
            · exact ok_root_2_2_4_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7169)
            · exact ok_root_2_2_4_b21_b28
            · exact ok_root_2_2_4_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7199)
            · exact ok_root_2_2_4_b21_b30
            · exact ok_root_2_2_4_b21_b31

private theorem ok_root_2_2_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.l T3_2.r T4_2.r T5_4.l suffix7232 = some suffix7233 := by decide +kernel

private theorem ok_root_2_2_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.l T3_2.r T4_2.r T5_4.r suffix7233 = some suffix7256 := by decide +kernel

private theorem ok_root_2_2_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.r T3_2.l T4_2.l T5_4.l suffix7256 = some suffix7257 := by decide +kernel

private theorem ok_root_2_2_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.r T3_2.l T4_2.l T5_4.r suffix7257 = some suffix7325 := by decide +kernel

private theorem ok_root_2_2_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.r T3_2.l T4_2.r T5_4.l suffix7325 = some suffix7325 := by decide +kernel

private theorem ok_root_2_2_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.r T3_2.l T4_2.r T5_4.r suffix7325 = some suffix7326 := by decide +kernel

private theorem ok_root_2_2_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.r T3_2.r T4_2.l T5_4.l suffix7326 = some suffix7327 := by decide +kernel

private theorem ok_root_2_2_4_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_4.r.l suffix7328 = some suffix7329 := by decide +kernel

private theorem ok_root_2_2_4_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_4.r.r suffix7329 = some suffix7362 := by decide +kernel

private theorem ok_root_2_2_4_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_4.r.l suffix7362 = some suffix7363 := by decide +kernel

private theorem ok_root_2_2_4_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_4.r.r suffix7363 = some suffix7396 := by decide +kernel

private theorem ok_root_2_2_4_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_4.r.l suffix7396 = some suffix7397 := by decide +kernel

private theorem ok_root_2_2_4_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_4.r.r suffix7397 = some suffix7430 := by decide +kernel

private theorem ok_root_2_2_4_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_4.r.l suffix7430 = some suffix7431 := by decide +kernel

private theorem ok_root_2_2_4_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_4.r.r suffix7431 = some suffix7464 := by decide +kernel

private theorem ok_root_2_2_4_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_4.r.l suffix7464 = some suffix7465 := by decide +kernel

private theorem ok_root_2_2_4_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_4.r.r suffix7465 = some suffix7466 := by decide +kernel

private theorem ok_root_2_2_4_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_4.r.l suffix7466 = some suffix7466 := by decide +kernel

private theorem ok_root_2_2_4_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_4.r.r suffix7466 = some suffix7467 := by decide +kernel

private theorem ok_root_2_2_4_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_4.r.l suffix7467 = some suffix7468 := by decide +kernel

private theorem ok_root_2_2_4_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_4.r.r suffix7468 = some suffix7469 := by decide +kernel

private theorem ok_root_2_2_4_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_4.r.l suffix7469 = some suffix7470 := by decide +kernel

private theorem ok_root_2_2_4_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_4.r.r suffix7470 = some suffix7471 := by decide +kernel

private theorem ok_root_2_2_4_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.l T5_4.r.l suffix7471 = some suffix7472 := by decide +kernel

private theorem ok_root_2_2_4_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.l T5_4.r.r suffix7472 = some suffix7503 := by decide +kernel

private theorem ok_root_2_2_4_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.r T5_4.r.l suffix7503 = some suffix7504 := by decide +kernel

private theorem ok_root_2_2_4_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.r T5_4.r.r suffix7504 = some suffix7535 := by decide +kernel

private theorem ok_root_2_2_4_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.l T5_4.r.l suffix7535 = some suffix7536 := by decide +kernel

private theorem ok_root_2_2_4_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.l T5_4.r.r suffix7536 = some suffix7569 := by decide +kernel

private theorem ok_root_2_2_4_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.r T5_4.r.l suffix7569 = some suffix7570 := by decide +kernel

private theorem ok_root_2_2_4_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.r T5_4.r.r suffix7570 = some suffix7603 := by decide +kernel

private theorem ok_root_2_2_4_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.l T5_4.r.l suffix7603 = some suffix7603 := by decide +kernel

private theorem ok_root_2_2_4_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.l T5_4.r.r suffix7603 = some suffix7604 := by decide +kernel

private theorem ok_root_2_2_4_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.r T5_4.r.l suffix7604 = some suffix7604 := by decide +kernel

private theorem ok_root_2_2_4_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.r T5_4.r.r suffix7604 = some suffix7605 := by decide +kernel

private theorem ok_root_2_2_4_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.l T5_4.r.l suffix7605 = some suffix7605 := by decide +kernel

private theorem ok_root_2_2_4_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_4.r.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.l T5_4.r.r suffix7605 = some suffix7606 := by decide +kernel

private theorem ok_root_2_2_4_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.r T5_4.r.l suffix7606 = some suffix7606 := by decide +kernel

private theorem ok_root_2_2_4_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_4.r.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.r T5_4.r.r suffix7606 = some suffix7607 := by decide +kernel

private theorem ok_root_2_2_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.r T3_2.r T4_2.l T5_4.r suffix7327 = some suffix7607 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_2.r T4_2.l T5_4.r suffix7328 = some suffix7607
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7471)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7464)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7329)
            · exact ok_root_2_2_4_b29_b0
            · exact ok_root_2_2_4_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7363)
            · exact ok_root_2_2_4_b29_b2
            · exact ok_root_2_2_4_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7397)
            · exact ok_root_2_2_4_b29_b4
            · exact ok_root_2_2_4_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7431)
            · exact ok_root_2_2_4_b29_b6
            · exact ok_root_2_2_4_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7467)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7465)
            · exact ok_root_2_2_4_b29_b8
            · exact ok_root_2_2_4_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7466)
            · exact ok_root_2_2_4_b29_b10
            · exact ok_root_2_2_4_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7468)
            · exact ok_root_2_2_4_b29_b12
            · exact ok_root_2_2_4_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7470)
            · exact ok_root_2_2_4_b29_b14
            · exact ok_root_2_2_4_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7603)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7535)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7472)
            · exact ok_root_2_2_4_b29_b16
            · exact ok_root_2_2_4_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7504)
            · exact ok_root_2_2_4_b29_b18
            · exact ok_root_2_2_4_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7536)
            · exact ok_root_2_2_4_b29_b20
            · exact ok_root_2_2_4_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7570)
            · exact ok_root_2_2_4_b29_b22
            · exact ok_root_2_2_4_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7603)
            · exact ok_root_2_2_4_b29_b24
            · exact ok_root_2_2_4_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7604)
            · exact ok_root_2_2_4_b29_b26
            · exact ok_root_2_2_4_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7605)
            · exact ok_root_2_2_4_b29_b28
            · exact ok_root_2_2_4_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7606)
            · exact ok_root_2_2_4_b29_b30
            · exact ok_root_2_2_4_b29_b31

private theorem ok_root_2_2_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.r T3_2.r T4_2.r T5_4.l suffix7607 = some suffix7607 := by decide +kernel

private theorem ok_root_2_2_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.r T3_2.r T4_2.r T5_4.r suffix7607 = some suffix7624 := by decide +kernel

private theorem ok_root_2_2_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_2.v).add T4_2.v).add T5_4.v) T1_0 T2_9 T3_2 T4_2 T5_4 suffix5954 = some suffix7624 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_2 T4_2 T5_4 suffix5955 = some suffix7624
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6723)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6497)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5964)
            · exact ok_root_2_2_4_b0
            · exact ok_root_2_2_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6088)
            · exact ok_root_2_2_4_b2
            · exact ok_root_2_2_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6094)
            · exact ok_root_2_2_4_b4
            · exact ok_root_2_2_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6490)
            · exact ok_root_2_2_4_b6
            · exact ok_root_2_2_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6498)
            · exact ok_root_2_2_4_b8
            · exact ok_root_2_2_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6547)
            · exact ok_root_2_2_4_b10
            · exact ok_root_2_2_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6549)
            · exact ok_root_2_2_4_b12
            · exact ok_root_2_2_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6720)
            · exact ok_root_2_2_4_b14
            · exact ok_root_2_2_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7256)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6724)
            · exact ok_root_2_2_4_b16
            · exact ok_root_2_2_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6838)
            · exact ok_root_2_2_4_b18
            · exact ok_root_2_2_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6846)
            · exact ok_root_2_2_4_b20
            · exact ok_root_2_2_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7233)
            · exact ok_root_2_2_4_b22
            · exact ok_root_2_2_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7257)
            · exact ok_root_2_2_4_b24
            · exact ok_root_2_2_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7325)
            · exact ok_root_2_2_4_b26
            · exact ok_root_2_2_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7327)
            · exact ok_root_2_2_4_b28
            · exact ok_root_2_2_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7607)
            · exact ok_root_2_2_4_b30
            · exact ok_root_2_2_4_b31

private theorem ok_root_2_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_9.l T3_2.l T4_2.l T5_5.l suffix7625 = some suffix7673 := by decide +kernel

private theorem ok_root_2_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_9.l T3_2.l T4_2.l T5_5.r suffix7673 = some suffix7674 := by decide +kernel

private theorem ok_root_2_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_9.l T3_2.l T4_2.r T5_5.l suffix7674 = some suffix7675 := by decide +kernel

private theorem ok_root_2_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_9.l T3_2.l T4_2.r T5_5.r suffix7675 = some suffix7675 := by decide +kernel

private theorem ok_root_2_2_5_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.l suffix7676 = some suffix7677 := by decide +kernel

private theorem ok_root_2_2_5_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.r suffix7677 = some suffix7678 := by decide +kernel

private theorem ok_root_2_2_5_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.l suffix7678 = some suffix7679 := by decide +kernel

private theorem ok_root_2_2_5_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.r suffix7679 = some suffix7679 := by decide +kernel

private theorem ok_root_2_2_5_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.l suffix7679 = some suffix7680 := by decide +kernel

private theorem ok_root_2_2_5_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.r suffix7680 = some suffix7681 := by decide +kernel

private theorem ok_root_2_2_5_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.l suffix7681 = some suffix7682 := by decide +kernel

private theorem ok_root_2_2_5_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.r suffix7682 = some suffix7682 := by decide +kernel

private theorem ok_root_2_2_5_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.l suffix7682 = some suffix7714 := by decide +kernel

private theorem ok_root_2_2_5_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.r suffix7714 = some suffix7715 := by decide +kernel

private theorem ok_root_2_2_5_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.l suffix7715 = some suffix7716 := by decide +kernel

private theorem ok_root_2_2_5_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.r suffix7716 = some suffix7717 := by decide +kernel

private theorem ok_root_2_2_5_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.l suffix7717 = some suffix7743 := by decide +kernel

private theorem ok_root_2_2_5_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.r suffix7743 = some suffix7744 := by decide +kernel

private theorem ok_root_2_2_5_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.l suffix7744 = some suffix7745 := by decide +kernel

private theorem ok_root_2_2_5_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.r suffix7745 = some suffix7746 := by decide +kernel

private theorem ok_root_2_2_5_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.l suffix7746 = some suffix7773 := by decide +kernel

private theorem ok_root_2_2_5_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.r suffix7773 = some suffix7774 := by decide +kernel

private theorem ok_root_2_2_5_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.l suffix7774 = some suffix7775 := by decide +kernel

private theorem ok_root_2_2_5_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.r suffix7775 = some suffix7776 := by decide +kernel

private theorem ok_root_2_2_5_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.l suffix7776 = some suffix7801 := by decide +kernel

private theorem ok_root_2_2_5_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.r suffix7801 = some suffix7802 := by decide +kernel

private theorem ok_root_2_2_5_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.l suffix7802 = some suffix7803 := by decide +kernel

private theorem ok_root_2_2_5_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.r suffix7803 = some suffix7804 := by decide +kernel

private theorem ok_root_2_2_5_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.l suffix7804 = some suffix7837 := by decide +kernel

private theorem ok_root_2_2_5_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.r suffix7837 = some suffix7868 := by decide +kernel

private theorem ok_root_2_2_5_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.l suffix7868 = some suffix7900 := by decide +kernel

private theorem ok_root_2_2_5_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.r suffix7900 = some suffix7901 := by decide +kernel

private theorem ok_root_2_2_5_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.l suffix7901 = some suffix7934 := by decide +kernel

private theorem ok_root_2_2_5_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.r suffix7934 = some suffix7967 := by decide +kernel

private theorem ok_root_2_2_5_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.l suffix7967 = some suffix8000 := by decide +kernel

private theorem ok_root_2_2_5_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.r suffix8000 = some suffix8001 := by decide +kernel

private theorem ok_root_2_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_9.l T3_2.r T4_2.l T5_5.l suffix7675 = some suffix8001 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_9.l T3_2.r T4_2.l T5_5.l suffix7676 = some suffix8001
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7746)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7682)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7677)
            · exact ok_root_2_2_5_b4_b0
            · exact ok_root_2_2_5_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7679)
            · exact ok_root_2_2_5_b4_b2
            · exact ok_root_2_2_5_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7680)
            · exact ok_root_2_2_5_b4_b4
            · exact ok_root_2_2_5_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7682)
            · exact ok_root_2_2_5_b4_b6
            · exact ok_root_2_2_5_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7714)
            · exact ok_root_2_2_5_b4_b8
            · exact ok_root_2_2_5_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7716)
            · exact ok_root_2_2_5_b4_b10
            · exact ok_root_2_2_5_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7743)
            · exact ok_root_2_2_5_b4_b12
            · exact ok_root_2_2_5_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7745)
            · exact ok_root_2_2_5_b4_b14
            · exact ok_root_2_2_5_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7804)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7776)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7773)
            · exact ok_root_2_2_5_b4_b16
            · exact ok_root_2_2_5_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7775)
            · exact ok_root_2_2_5_b4_b18
            · exact ok_root_2_2_5_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7801)
            · exact ok_root_2_2_5_b4_b20
            · exact ok_root_2_2_5_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7803)
            · exact ok_root_2_2_5_b4_b22
            · exact ok_root_2_2_5_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7901)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7837)
            · exact ok_root_2_2_5_b4_b24
            · exact ok_root_2_2_5_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7900)
            · exact ok_root_2_2_5_b4_b26
            · exact ok_root_2_2_5_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7934)
            · exact ok_root_2_2_5_b4_b28
            · exact ok_root_2_2_5_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8000)
            · exact ok_root_2_2_5_b4_b30
            · exact ok_root_2_2_5_b4_b31

private theorem ok_root_2_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_9.l T3_2.r T4_2.l T5_5.r suffix8001 = some suffix8002 := by decide +kernel

private theorem ok_root_2_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_9.l T3_2.r T4_2.r T5_5.l suffix8002 = some suffix8009 := by decide +kernel

private theorem ok_root_2_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_9.l T3_2.r T4_2.r T5_5.r suffix8009 = some suffix8010 := by decide +kernel

private theorem ok_root_2_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.l T4_2.l T5_5.l suffix8010 = some suffix8132 := by decide +kernel

private theorem ok_root_2_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.l T4_2.l T5_5.r suffix8132 = some suffix8138 := by decide +kernel

private theorem ok_root_2_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.l T4_2.r T5_5.l suffix8138 = some suffix8140 := by decide +kernel

private theorem ok_root_2_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.l T4_2.r T5_5.r suffix8140 = some suffix8140 := by decide +kernel

private theorem ok_root_2_2_5_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.l suffix8141 = some suffix8174 := by decide +kernel

private theorem ok_root_2_2_5_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.r suffix8174 = some suffix8175 := by decide +kernel

private theorem ok_root_2_2_5_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.l suffix8175 = some suffix8176 := by decide +kernel

private theorem ok_root_2_2_5_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.r suffix8176 = some suffix8177 := by decide +kernel

private theorem ok_root_2_2_5_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.l suffix8177 = some suffix8209 := by decide +kernel

private theorem ok_root_2_2_5_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.r suffix8209 = some suffix8241 := by decide +kernel

private theorem ok_root_2_2_5_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.l suffix8241 = some suffix8242 := by decide +kernel

private theorem ok_root_2_2_5_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.r suffix8242 = some suffix8243 := by decide +kernel

private theorem ok_root_2_2_5_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.l suffix8243 = some suffix8244 := by decide +kernel

private theorem ok_root_2_2_5_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.r suffix8244 = some suffix8245 := by decide +kernel

private theorem ok_root_2_2_5_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.l suffix8245 = some suffix8246 := by decide +kernel

private theorem ok_root_2_2_5_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.r suffix8246 = some suffix8247 := by decide +kernel

private theorem ok_root_2_2_5_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.l suffix8247 = some suffix8248 := by decide +kernel

private theorem ok_root_2_2_5_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.r suffix8248 = some suffix8249 := by decide +kernel

private theorem ok_root_2_2_5_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.l suffix8249 = some suffix8250 := by decide +kernel

private theorem ok_root_2_2_5_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.r suffix8250 = some suffix8251 := by decide +kernel

private theorem ok_root_2_2_5_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.l suffix8251 = some suffix8284 := by decide +kernel

private theorem ok_root_2_2_5_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.r suffix8284 = some suffix8317 := by decide +kernel

private theorem ok_root_2_2_5_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.l suffix8317 = some suffix8350 := by decide +kernel

private theorem ok_root_2_2_5_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.r suffix8350 = some suffix8381 := by decide +kernel

private theorem ok_root_2_2_5_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.l suffix8381 = some suffix8414 := by decide +kernel

private theorem ok_root_2_2_5_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.r suffix8414 = some suffix8447 := by decide +kernel

private theorem ok_root_2_2_5_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.l suffix8447 = some suffix8480 := by decide +kernel

private theorem ok_root_2_2_5_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.r suffix8480 = some suffix8513 := by decide +kernel

private theorem ok_root_2_2_5_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.l suffix8513 = some suffix8546 := by decide +kernel

private theorem ok_root_2_2_5_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.r suffix8546 = some suffix8579 := by decide +kernel

private theorem ok_root_2_2_5_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.l suffix8579 = some suffix8605 := by decide +kernel

private theorem ok_root_2_2_5_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.r suffix8605 = some suffix8634 := by decide +kernel

private theorem ok_root_2_2_5_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.l suffix8634 = some suffix8667 := by decide +kernel

private theorem ok_root_2_2_5_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.r suffix8667 = some suffix8700 := by decide +kernel

private theorem ok_root_2_2_5_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.l suffix8700 = some suffix8731 := by decide +kernel

private theorem ok_root_2_2_5_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.r suffix8731 = some suffix8764 := by decide +kernel

private theorem ok_root_2_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.r T4_2.l T5_5.l suffix8140 = some suffix8764 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_9.r T3_2.r T4_2.l T5_5.l suffix8141 = some suffix8764
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8251)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8243)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8177)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8174)
            · exact ok_root_2_2_5_b12_b0
            · exact ok_root_2_2_5_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8176)
            · exact ok_root_2_2_5_b12_b2
            · exact ok_root_2_2_5_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8209)
            · exact ok_root_2_2_5_b12_b4
            · exact ok_root_2_2_5_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8242)
            · exact ok_root_2_2_5_b12_b6
            · exact ok_root_2_2_5_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8244)
            · exact ok_root_2_2_5_b12_b8
            · exact ok_root_2_2_5_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8246)
            · exact ok_root_2_2_5_b12_b10
            · exact ok_root_2_2_5_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8248)
            · exact ok_root_2_2_5_b12_b12
            · exact ok_root_2_2_5_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8250)
            · exact ok_root_2_2_5_b12_b14
            · exact ok_root_2_2_5_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8513)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8284)
            · exact ok_root_2_2_5_b12_b16
            · exact ok_root_2_2_5_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8350)
            · exact ok_root_2_2_5_b12_b18
            · exact ok_root_2_2_5_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
            · exact ok_root_2_2_5_b12_b20
            · exact ok_root_2_2_5_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8480)
            · exact ok_root_2_2_5_b12_b22
            · exact ok_root_2_2_5_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8546)
            · exact ok_root_2_2_5_b12_b24
            · exact ok_root_2_2_5_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8605)
            · exact ok_root_2_2_5_b12_b26
            · exact ok_root_2_2_5_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8667)
            · exact ok_root_2_2_5_b12_b28
            · exact ok_root_2_2_5_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8731)
            · exact ok_root_2_2_5_b12_b30
            · exact ok_root_2_2_5_b12_b31

private theorem ok_root_2_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.r T4_2.l T5_5.r suffix8764 = some suffix8906 := by decide +kernel

private theorem ok_root_2_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.r T4_2.r T5_5.l suffix8906 = some suffix8915 := by decide +kernel

private theorem ok_root_2_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.r T4_2.r T5_5.r suffix8915 = some suffix8919 := by decide +kernel

private theorem ok_root_2_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.l T4_2.l T5_5.l suffix8919 = some suffix8999 := by decide +kernel

private theorem ok_root_2_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.l T4_2.l T5_5.r suffix8999 = some suffix9000 := by decide +kernel

private theorem ok_root_2_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.l T4_2.r T5_5.l suffix9000 = some suffix9004 := by decide +kernel

private theorem ok_root_2_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.l T4_2.r T5_5.r suffix9004 = some suffix9004 := by decide +kernel

private theorem ok_root_2_2_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.l suffix9005 = some suffix9033 := by decide +kernel

private theorem ok_root_2_2_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.r suffix9033 = some suffix9034 := by decide +kernel

private theorem ok_root_2_2_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.l suffix9034 = some suffix9058 := by decide +kernel

private theorem ok_root_2_2_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.r suffix9058 = some suffix9059 := by decide +kernel

private theorem ok_root_2_2_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.l suffix9059 = some suffix9089 := by decide +kernel

private theorem ok_root_2_2_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.r suffix9089 = some suffix9090 := by decide +kernel

private theorem ok_root_2_2_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.l suffix9090 = some suffix9091 := by decide +kernel

private theorem ok_root_2_2_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.r suffix9091 = some suffix9092 := by decide +kernel

private theorem ok_root_2_2_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.l suffix9092 = some suffix9125 := by decide +kernel

private theorem ok_root_2_2_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.r suffix9125 = some suffix9156 := by decide +kernel

private theorem ok_root_2_2_5_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.l suffix9156 = some suffix9189 := by decide +kernel

private theorem ok_root_2_2_5_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.r suffix9189 = some suffix9218 := by decide +kernel

private theorem ok_root_2_2_5_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.l suffix9218 = some suffix9251 := by decide +kernel

private theorem ok_root_2_2_5_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.r suffix9251 = some suffix9284 := by decide +kernel

private theorem ok_root_2_2_5_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.l suffix9284 = some suffix9317 := by decide +kernel

private theorem ok_root_2_2_5_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.r suffix9317 = some suffix9350 := by decide +kernel

private theorem ok_root_2_2_5_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.l suffix9350 = some suffix9351 := by decide +kernel

private theorem ok_root_2_2_5_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.r suffix9351 = some suffix9352 := by decide +kernel

private theorem ok_root_2_2_5_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.l suffix9352 = some suffix9353 := by decide +kernel

private theorem ok_root_2_2_5_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.r suffix9353 = some suffix9354 := by decide +kernel

private theorem ok_root_2_2_5_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.l suffix9354 = some suffix9355 := by decide +kernel

private theorem ok_root_2_2_5_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.r suffix9355 = some suffix9356 := by decide +kernel

private theorem ok_root_2_2_5_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.l suffix9356 = some suffix9357 := by decide +kernel

private theorem ok_root_2_2_5_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.r suffix9357 = some suffix9358 := by decide +kernel

private theorem ok_root_2_2_5_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.l suffix9358 = some suffix9390 := by decide +kernel

private theorem ok_root_2_2_5_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.r suffix9390 = some suffix9406 := by decide +kernel

private theorem ok_root_2_2_5_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.l suffix9406 = some suffix9437 := by decide +kernel

private theorem ok_root_2_2_5_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.r suffix9437 = some suffix9448 := by decide +kernel

private theorem ok_root_2_2_5_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.l suffix9448 = some suffix9481 := by decide +kernel

private theorem ok_root_2_2_5_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.r suffix9481 = some suffix9511 := by decide +kernel

private theorem ok_root_2_2_5_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.l suffix9511 = some suffix9544 := by decide +kernel

private theorem ok_root_2_2_5_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.r suffix9544 = some suffix9576 := by decide +kernel

private theorem ok_root_2_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.r T4_2.l T5_5.l suffix9004 = some suffix9576 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.l T3_2.r T4_2.l T5_5.l suffix9005 = some suffix9576
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9350)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9092)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9059)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9033)
            · exact ok_root_2_2_5_b20_b0
            · exact ok_root_2_2_5_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9058)
            · exact ok_root_2_2_5_b20_b2
            · exact ok_root_2_2_5_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9089)
            · exact ok_root_2_2_5_b20_b4
            · exact ok_root_2_2_5_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9091)
            · exact ok_root_2_2_5_b20_b6
            · exact ok_root_2_2_5_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9125)
            · exact ok_root_2_2_5_b20_b8
            · exact ok_root_2_2_5_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9189)
            · exact ok_root_2_2_5_b20_b10
            · exact ok_root_2_2_5_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9251)
            · exact ok_root_2_2_5_b20_b12
            · exact ok_root_2_2_5_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9317)
            · exact ok_root_2_2_5_b20_b14
            · exact ok_root_2_2_5_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9358)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
            · exact ok_root_2_2_5_b20_b16
            · exact ok_root_2_2_5_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9353)
            · exact ok_root_2_2_5_b20_b18
            · exact ok_root_2_2_5_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9355)
            · exact ok_root_2_2_5_b20_b20
            · exact ok_root_2_2_5_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9357)
            · exact ok_root_2_2_5_b20_b22
            · exact ok_root_2_2_5_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9390)
            · exact ok_root_2_2_5_b20_b24
            · exact ok_root_2_2_5_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9437)
            · exact ok_root_2_2_5_b20_b26
            · exact ok_root_2_2_5_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9481)
            · exact ok_root_2_2_5_b20_b28
            · exact ok_root_2_2_5_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9544)
            · exact ok_root_2_2_5_b20_b30
            · exact ok_root_2_2_5_b20_b31

private theorem ok_root_2_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.r T4_2.l T5_5.r suffix9576 = some suffix9584 := by decide +kernel

private theorem ok_root_2_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.r T4_2.r T5_5.l suffix9584 = some suffix9738 := by decide +kernel

private theorem ok_root_2_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.r T4_2.r T5_5.r suffix9738 = some suffix9741 := by decide +kernel

private theorem ok_root_2_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.l T4_2.l T5_5.l suffix9741 = some suffix9928 := by decide +kernel

private theorem ok_root_2_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.l T4_2.l T5_5.r suffix9928 = some suffix9933 := by decide +kernel

private theorem ok_root_2_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.l T4_2.r T5_5.l suffix9933 = some suffix9941 := by decide +kernel

private theorem ok_root_2_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.l T4_2.r T5_5.r suffix9941 = some suffix9942 := by decide +kernel

private theorem ok_root_2_2_5_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.l suffix9943 = some suffix9976 := by decide +kernel

private theorem ok_root_2_2_5_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.r suffix9976 = some suffix10009 := by decide +kernel

private theorem ok_root_2_2_5_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.l suffix10009 = some suffix10042 := by decide +kernel

private theorem ok_root_2_2_5_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.r suffix10042 = some suffix10075 := by decide +kernel

private theorem ok_root_2_2_5_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.l suffix10075 = some suffix10108 := by decide +kernel

private theorem ok_root_2_2_5_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.r suffix10108 = some suffix10141 := by decide +kernel

private theorem ok_root_2_2_5_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.l suffix10141 = some suffix10174 := by decide +kernel

private theorem ok_root_2_2_5_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.r suffix10174 = some suffix10207 := by decide +kernel

private theorem ok_root_2_2_5_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.l suffix10207 = some suffix10240 := by decide +kernel

private theorem ok_root_2_2_5_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.r suffix10240 = some suffix10273 := by decide +kernel

private theorem ok_root_2_2_5_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.l suffix10273 = some suffix10306 := by decide +kernel

private theorem ok_root_2_2_5_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.r suffix10306 = some suffix10339 := by decide +kernel

private theorem ok_root_2_2_5_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.l suffix10339 = some suffix10372 := by decide +kernel

private theorem ok_root_2_2_5_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.r suffix10372 = some suffix10405 := by decide +kernel

private theorem ok_root_2_2_5_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.l suffix10405 = some suffix10438 := by decide +kernel

private theorem ok_root_2_2_5_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.r suffix10438 = some suffix10471 := by decide +kernel

private theorem ok_root_2_2_5_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.l suffix10471 = some suffix10504 := by decide +kernel

private theorem ok_root_2_2_5_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.r suffix10504 = some suffix10534 := by decide +kernel

private theorem ok_root_2_2_5_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.l suffix10534 = some suffix10567 := by decide +kernel

private theorem ok_root_2_2_5_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.r suffix10567 = some suffix10598 := by decide +kernel

private theorem ok_root_2_2_5_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.l suffix10598 = some suffix10631 := by decide +kernel

private theorem ok_root_2_2_5_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.r suffix10631 = some suffix10664 := by decide +kernel

private theorem ok_root_2_2_5_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.l suffix10664 = some suffix10697 := by decide +kernel

private theorem ok_root_2_2_5_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.r suffix10697 = some suffix10730 := by decide +kernel

private theorem ok_root_2_2_5_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.l suffix10730 = some suffix10760 := by decide +kernel

private theorem ok_root_2_2_5_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.r suffix10760 = some suffix10787 := by decide +kernel

private theorem ok_root_2_2_5_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.l suffix10787 = some suffix10818 := by decide +kernel

private theorem ok_root_2_2_5_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.r suffix10818 = some suffix10850 := by decide +kernel

private theorem ok_root_2_2_5_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.l suffix10850 = some suffix10883 := by decide +kernel

private theorem ok_root_2_2_5_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.r suffix10883 = some suffix10916 := by decide +kernel

private theorem ok_root_2_2_5_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.l suffix10916 = some suffix10949 := by decide +kernel

private theorem ok_root_2_2_5_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.r suffix10949 = some suffix10982 := by decide +kernel

private theorem ok_root_2_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.r T4_2.l T5_5.l suffix9942 = some suffix10982 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_2.r T4_2.l T5_5.l suffix9943 = some suffix10982
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10471)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10075)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
            · exact ok_root_2_2_5_b28_b0
            · exact ok_root_2_2_5_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10042)
            · exact ok_root_2_2_5_b28_b2
            · exact ok_root_2_2_5_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10108)
            · exact ok_root_2_2_5_b28_b4
            · exact ok_root_2_2_5_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
            · exact ok_root_2_2_5_b28_b6
            · exact ok_root_2_2_5_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10339)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10240)
            · exact ok_root_2_2_5_b28_b8
            · exact ok_root_2_2_5_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10306)
            · exact ok_root_2_2_5_b28_b10
            · exact ok_root_2_2_5_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10372)
            · exact ok_root_2_2_5_b28_b12
            · exact ok_root_2_2_5_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10438)
            · exact ok_root_2_2_5_b28_b14
            · exact ok_root_2_2_5_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10730)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10598)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10504)
            · exact ok_root_2_2_5_b28_b16
            · exact ok_root_2_2_5_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10567)
            · exact ok_root_2_2_5_b28_b18
            · exact ok_root_2_2_5_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10631)
            · exact ok_root_2_2_5_b28_b20
            · exact ok_root_2_2_5_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10697)
            · exact ok_root_2_2_5_b28_b22
            · exact ok_root_2_2_5_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10850)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10760)
            · exact ok_root_2_2_5_b28_b24
            · exact ok_root_2_2_5_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10818)
            · exact ok_root_2_2_5_b28_b26
            · exact ok_root_2_2_5_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10883)
            · exact ok_root_2_2_5_b28_b28
            · exact ok_root_2_2_5_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10949)
            · exact ok_root_2_2_5_b28_b30
            · exact ok_root_2_2_5_b28_b31

private theorem ok_root_2_2_5_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.r.l suffix10983 = some suffix11005 := by decide +kernel

private theorem ok_root_2_2_5_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.r.r suffix11005 = some suffix11005 := by decide +kernel

private theorem ok_root_2_2_5_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.r.l suffix11005 = some suffix11023 := by decide +kernel

private theorem ok_root_2_2_5_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.r.r suffix11023 = some suffix11023 := by decide +kernel

private theorem ok_root_2_2_5_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.r.l suffix11023 = some suffix11056 := by decide +kernel

private theorem ok_root_2_2_5_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.r.r suffix11056 = some suffix11057 := by decide +kernel

private theorem ok_root_2_2_5_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.r.l suffix11057 = some suffix11090 := by decide +kernel

private theorem ok_root_2_2_5_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.r.r suffix11090 = some suffix11091 := by decide +kernel

private theorem ok_root_2_2_5_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.r.l suffix11091 = some suffix11113 := by decide +kernel

private theorem ok_root_2_2_5_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.r.r suffix11113 = some suffix11114 := by decide +kernel

private theorem ok_root_2_2_5_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.r.l suffix11114 = some suffix11137 := by decide +kernel

private theorem ok_root_2_2_5_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.r.r suffix11137 = some suffix11138 := by decide +kernel

private theorem ok_root_2_2_5_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.r.l suffix11138 = some suffix11171 := by decide +kernel

private theorem ok_root_2_2_5_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.r.r suffix11171 = some suffix11172 := by decide +kernel

private theorem ok_root_2_2_5_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.r.l suffix11172 = some suffix11205 := by decide +kernel

private theorem ok_root_2_2_5_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.r.r suffix11205 = some suffix11206 := by decide +kernel

private theorem ok_root_2_2_5_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.r.l suffix11206 = some suffix11207 := by decide +kernel

private theorem ok_root_2_2_5_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.r.r suffix11207 = some suffix11207 := by decide +kernel

private theorem ok_root_2_2_5_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.r.l suffix11207 = some suffix11217 := by decide +kernel

private theorem ok_root_2_2_5_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.r.r suffix11217 = some suffix11217 := by decide +kernel

private theorem ok_root_2_2_5_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.r.l suffix11217 = some suffix11244 := by decide +kernel

private theorem ok_root_2_2_5_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.r.r suffix11244 = some suffix11245 := by decide +kernel

private theorem ok_root_2_2_5_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.r.l suffix11245 = some suffix11276 := by decide +kernel

private theorem ok_root_2_2_5_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.r.r suffix11276 = some suffix11277 := by decide +kernel

private theorem ok_root_2_2_5_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.r.l suffix11277 = some suffix11284 := by decide +kernel

private theorem ok_root_2_2_5_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.r.r suffix11284 = some suffix11284 := by decide +kernel

private theorem ok_root_2_2_5_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.r.l suffix11284 = some suffix11300 := by decide +kernel

private theorem ok_root_2_2_5_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.r.r suffix11300 = some suffix11301 := by decide +kernel

private theorem ok_root_2_2_5_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.r.l suffix11301 = some suffix11326 := by decide +kernel

private theorem ok_root_2_2_5_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.r.r suffix11326 = some suffix11327 := by decide +kernel

private theorem ok_root_2_2_5_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.r.l suffix11327 = some suffix11360 := by decide +kernel

private theorem ok_root_2_2_5_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.r.r suffix11360 = some suffix11374 := by decide +kernel

private theorem ok_root_2_2_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.r T4_2.l T5_5.r suffix10982 = some suffix11374 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_2.r T4_2.l T5_5.r suffix10983 = some suffix11374
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11206)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11091)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11023)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11005)
            · exact ok_root_2_2_5_b29_b0
            · exact ok_root_2_2_5_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11023)
            · exact ok_root_2_2_5_b29_b2
            · exact ok_root_2_2_5_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11056)
            · exact ok_root_2_2_5_b29_b4
            · exact ok_root_2_2_5_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11090)
            · exact ok_root_2_2_5_b29_b6
            · exact ok_root_2_2_5_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11113)
            · exact ok_root_2_2_5_b29_b8
            · exact ok_root_2_2_5_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11137)
            · exact ok_root_2_2_5_b29_b10
            · exact ok_root_2_2_5_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11171)
            · exact ok_root_2_2_5_b29_b12
            · exact ok_root_2_2_5_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11205)
            · exact ok_root_2_2_5_b29_b14
            · exact ok_root_2_2_5_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11277)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11217)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11207)
            · exact ok_root_2_2_5_b29_b16
            · exact ok_root_2_2_5_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11217)
            · exact ok_root_2_2_5_b29_b18
            · exact ok_root_2_2_5_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11244)
            · exact ok_root_2_2_5_b29_b20
            · exact ok_root_2_2_5_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11276)
            · exact ok_root_2_2_5_b29_b22
            · exact ok_root_2_2_5_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11284)
            · exact ok_root_2_2_5_b29_b24
            · exact ok_root_2_2_5_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11300)
            · exact ok_root_2_2_5_b29_b26
            · exact ok_root_2_2_5_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11326)
            · exact ok_root_2_2_5_b29_b28
            · exact ok_root_2_2_5_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11360)
            · exact ok_root_2_2_5_b29_b30
            · exact ok_root_2_2_5_b29_b31

private theorem ok_root_2_2_5_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.r.l T5_5.l.l suffix11375 = some suffix11403 := by decide +kernel

private theorem ok_root_2_2_5_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.r.l T5_5.l.r suffix11403 = some suffix11425 := by decide +kernel

private theorem ok_root_2_2_5_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.r.r T5_5.l.l suffix11425 = some suffix11426 := by decide +kernel

private theorem ok_root_2_2_5_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.r.r T5_5.l.r suffix11426 = some suffix11427 := by decide +kernel

private theorem ok_root_2_2_5_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.r.l T5_5.l.l suffix11427 = some suffix11460 := by decide +kernel

private theorem ok_root_2_2_5_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.r.l T5_5.l.r suffix11460 = some suffix11493 := by decide +kernel

private theorem ok_root_2_2_5_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.r.r T5_5.l.l suffix11493 = some suffix11494 := by decide +kernel

private theorem ok_root_2_2_5_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.r.r T5_5.l.r suffix11494 = some suffix11495 := by decide +kernel

private theorem ok_root_2_2_5_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.r.l T5_5.l.l suffix11495 = some suffix11496 := by decide +kernel

private theorem ok_root_2_2_5_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.r.l T5_5.l.r suffix11496 = some suffix11513 := by decide +kernel

private theorem ok_root_2_2_5_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.r.r T5_5.l.l suffix11513 = some suffix11513 := by decide +kernel

private theorem ok_root_2_2_5_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.r.r T5_5.l.r suffix11513 = some suffix11514 := by decide +kernel

private theorem ok_root_2_2_5_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.r.l T5_5.l.l suffix11514 = some suffix11543 := by decide +kernel

private theorem ok_root_2_2_5_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.r.l T5_5.l.r suffix11543 = some suffix11576 := by decide +kernel

private theorem ok_root_2_2_5_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.r.r T5_5.l.l suffix11576 = some suffix11577 := by decide +kernel

private theorem ok_root_2_2_5_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.r.r T5_5.l.r suffix11577 = some suffix11578 := by decide +kernel

private theorem ok_root_2_2_5_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.r.l T5_5.l.l suffix11578 = some suffix11606 := by decide +kernel

private theorem ok_root_2_2_5_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.r.l T5_5.l.r suffix11606 = some suffix11625 := by decide +kernel

private theorem ok_root_2_2_5_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.r.r T5_5.l.l suffix11625 = some suffix11626 := by decide +kernel

private theorem ok_root_2_2_5_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.r.r T5_5.l.r suffix11626 = some suffix11627 := by decide +kernel

private theorem ok_root_2_2_5_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.r.l T5_5.l.l suffix11627 = some suffix11660 := by decide +kernel

private theorem ok_root_2_2_5_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.r.l T5_5.l.r suffix11660 = some suffix11693 := by decide +kernel

private theorem ok_root_2_2_5_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.r.r T5_5.l.l suffix11693 = some suffix11694 := by decide +kernel

private theorem ok_root_2_2_5_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.r.r T5_5.l.r suffix11694 = some suffix11711 := by decide +kernel

private theorem ok_root_2_2_5_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.r.l T5_5.l.l suffix11711 = some suffix11725 := by decide +kernel

private theorem ok_root_2_2_5_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.r.l T5_5.l.r suffix11725 = some suffix11744 := by decide +kernel

private theorem ok_root_2_2_5_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.r.r T5_5.l.l suffix11744 = some suffix11745 := by decide +kernel

private theorem ok_root_2_2_5_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.r.r T5_5.l.r suffix11745 = some suffix11746 := by decide +kernel

private theorem ok_root_2_2_5_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.r.l T5_5.l.l suffix11746 = some suffix11776 := by decide +kernel

private theorem ok_root_2_2_5_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.r.l T5_5.l.r suffix11776 = some suffix11809 := by decide +kernel

private theorem ok_root_2_2_5_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.r.r T5_5.l.l suffix11809 = some suffix11810 := by decide +kernel

private theorem ok_root_2_2_5_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.r.r T5_5.l.r suffix11810 = some suffix11828 := by decide +kernel

private theorem ok_root_2_2_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.r T4_2.r T5_5.l suffix11374 = some suffix11828 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_2.r T4_2.r T5_5.l suffix11375 = some suffix11828
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11578)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11495)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11403)
            · exact ok_root_2_2_5_b30_b0
            · exact ok_root_2_2_5_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11426)
            · exact ok_root_2_2_5_b30_b2
            · exact ok_root_2_2_5_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11460)
            · exact ok_root_2_2_5_b30_b4
            · exact ok_root_2_2_5_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11494)
            · exact ok_root_2_2_5_b30_b6
            · exact ok_root_2_2_5_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11514)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11496)
            · exact ok_root_2_2_5_b30_b8
            · exact ok_root_2_2_5_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11513)
            · exact ok_root_2_2_5_b30_b10
            · exact ok_root_2_2_5_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11543)
            · exact ok_root_2_2_5_b30_b12
            · exact ok_root_2_2_5_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11577)
            · exact ok_root_2_2_5_b30_b14
            · exact ok_root_2_2_5_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11711)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11606)
            · exact ok_root_2_2_5_b30_b16
            · exact ok_root_2_2_5_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11626)
            · exact ok_root_2_2_5_b30_b18
            · exact ok_root_2_2_5_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11660)
            · exact ok_root_2_2_5_b30_b20
            · exact ok_root_2_2_5_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11694)
            · exact ok_root_2_2_5_b30_b22
            · exact ok_root_2_2_5_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11746)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11725)
            · exact ok_root_2_2_5_b30_b24
            · exact ok_root_2_2_5_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11745)
            · exact ok_root_2_2_5_b30_b26
            · exact ok_root_2_2_5_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11776)
            · exact ok_root_2_2_5_b30_b28
            · exact ok_root_2_2_5_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11810)
            · exact ok_root_2_2_5_b30_b30
            · exact ok_root_2_2_5_b30_b31

private theorem ok_root_2_2_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.r T4_2.r T5_5.r suffix11828 = some suffix11945 := by decide +kernel

private theorem ok_root_2_2_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_2.v).add T4_2.v).add T5_5.v) T1_0 T2_9 T3_2 T4_2 T5_5 suffix7624 = some suffix11945 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_2 T4_2 T5_5 suffix7625 = some suffix11945
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8919)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8010)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7673)
            · exact ok_root_2_2_5_b0
            · exact ok_root_2_2_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7675)
            · exact ok_root_2_2_5_b2
            · exact ok_root_2_2_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8001)
            · exact ok_root_2_2_5_b4
            · exact ok_root_2_2_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8009)
            · exact ok_root_2_2_5_b6
            · exact ok_root_2_2_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8132)
            · exact ok_root_2_2_5_b8
            · exact ok_root_2_2_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8140)
            · exact ok_root_2_2_5_b10
            · exact ok_root_2_2_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8764)
            · exact ok_root_2_2_5_b12
            · exact ok_root_2_2_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
            · exact ok_root_2_2_5_b14
            · exact ok_root_2_2_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9741)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8999)
            · exact ok_root_2_2_5_b16
            · exact ok_root_2_2_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9004)
            · exact ok_root_2_2_5_b18
            · exact ok_root_2_2_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9576)
            · exact ok_root_2_2_5_b20
            · exact ok_root_2_2_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9738)
            · exact ok_root_2_2_5_b22
            · exact ok_root_2_2_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9942)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9928)
            · exact ok_root_2_2_5_b24
            · exact ok_root_2_2_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9941)
            · exact ok_root_2_2_5_b26
            · exact ok_root_2_2_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10982)
            · exact ok_root_2_2_5_b28
            · exact ok_root_2_2_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11828)
            · exact ok_root_2_2_5_b30
            · exact ok_root_2_2_5_b31

private theorem ok_root_2_2_6 : run_root_2_2 T5_6 suffix11945 = some suffix11949 := by decide +kernel

private theorem ok_root_2_2_7 : run_root_2_2 T5_7 suffix11949 = some suffix11949 := by decide +kernel

private theorem ok_root_2_2_8 : run_root_2_2 T5_8 suffix11949 = some suffix11949 := by decide +kernel

private theorem ok_root_2_2_9 : run_root_2_2 T5_9 suffix11949 = some suffix11949 := by decide +kernel

private theorem ok_root_2_2_10 : run_root_2_2 T5_10 suffix11949 = some suffix11949 := by decide +kernel

private theorem ok_root_2_2_11 : run_root_2_2 T5_11 suffix11949 = some suffix11949 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix5953 = some suffix11949 := by
  have h12 : allH [] run_root_2_2 suffix11949 = some suffix11949 := rfl
  have h11 := prepend (f := run_root_2_2) ok_root_2_2_11 h12
  have h10 := prepend (f := run_root_2_2) ok_root_2_2_10 h11
  have h9 := prepend (f := run_root_2_2) ok_root_2_2_9 h10
  have h8 := prepend (f := run_root_2_2) ok_root_2_2_8 h9
  have h7 := prepend (f := run_root_2_2) ok_root_2_2_7 h8
  have h6 := prepend (f := run_root_2_2) ok_root_2_2_6 h7
  have h5 := prepend (f := run_root_2_2) ok_root_2_2_5 h6
  have h4 := prepend (f := run_root_2_2) ok_root_2_2_4 h5
  have h3 := prepend (f := run_root_2_2) ok_root_2_2_3 h4
  have h2 := prepend (f := run_root_2_2) ok_root_2_2_2 h3
  have h1 := prepend (f := run_root_2_2) ok_root_2_2_1 h2
  have h0 := prepend (f := run_root_2_2) ok_root_2_2_0 h1
  exact h0

private theorem ok_root_2_3 : run_root_2 T4_3 suffix11949 = some suffix11959 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix11959 = some suffix11963 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix11963 = some suffix11966 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix11966 = some suffix11967 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix11967 = some suffix11978 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix11978 = some suffix12008 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix12008 = some suffix12009 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix12009 = some suffix12009 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix12009 = some suffix12009 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix3144 = some suffix12009 := by
  have h12 : allH [] run_root_2 suffix12009 = some suffix12009 := rfl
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

private noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_9.v).add T3_3.v).add v.v) T1_0 T2_9 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix12009 = some suffix12009 := by decide +kernel

private noncomputable def run_root_3_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_3.v).add T4_1.v).add v.v) T1_0 T2_9 T3_3 T4_1 v

private theorem ok_root_3_1_0 : run_root_3_1 T5_0 suffix12009 = some suffix12009 := by decide +kernel

private theorem ok_root_3_1_1 : run_root_3_1 T5_1 suffix12009 = some suffix12009 := by decide +kernel

private theorem ok_root_3_1_2 : run_root_3_1 T5_2 suffix12009 = some suffix12009 := by decide +kernel

private theorem ok_root_3_1_3 : run_root_3_1 T5_3 suffix12009 = some suffix12009 := by decide +kernel

private theorem ok_root_3_1_4 : run_root_3_1 T5_4 suffix12009 = some suffix12088 := by decide +kernel

private theorem ok_root_3_1_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.l T4_1.l T5_5.l suffix12089 = some suffix12089 := by decide +kernel

private theorem ok_root_3_1_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.l T4_1.l T5_5.r suffix12089 = some suffix12089 := by decide +kernel

private theorem ok_root_3_1_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.l T4_1.r T5_5.l suffix12089 = some suffix12141 := by decide +kernel

private theorem ok_root_3_1_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.l T4_1.r T5_5.r suffix12141 = some suffix12143 := by decide +kernel

private theorem ok_root_3_1_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.r T4_1.l T5_5.l suffix12143 = some suffix12143 := by decide +kernel

private theorem ok_root_3_1_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.r T4_1.l T5_5.r suffix12143 = some suffix12143 := by decide +kernel

private theorem ok_root_3_1_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.r T4_1.r T5_5.l suffix12143 = some suffix12143 := by decide +kernel

private theorem ok_root_3_1_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.r T4_1.r T5_5.r suffix12143 = some suffix12143 := by decide +kernel

private theorem ok_root_3_1_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.l T4_1.l T5_5.l suffix12143 = some suffix12144 := by decide +kernel

private theorem ok_root_3_1_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.l T4_1.l T5_5.r suffix12144 = some suffix12144 := by decide +kernel

private theorem ok_root_3_1_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.l T4_1.r T5_5.l suffix12144 = some suffix12295 := by decide +kernel

private theorem ok_root_3_1_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.l T4_1.r T5_5.r suffix12295 = some suffix12309 := by decide +kernel

private theorem ok_root_3_1_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.r T4_1.l T5_5.l suffix12309 = some suffix12309 := by decide +kernel

private theorem ok_root_3_1_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.r T4_1.l T5_5.r suffix12309 = some suffix12309 := by decide +kernel

private theorem ok_root_3_1_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.r T4_1.r T5_5.l suffix12309 = some suffix12310 := by decide +kernel

private theorem ok_root_3_1_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.r T4_1.r T5_5.r suffix12310 = some suffix12311 := by decide +kernel

private theorem ok_root_3_1_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.l T4_1.l T5_5.l suffix12311 = some suffix12311 := by decide +kernel

private theorem ok_root_3_1_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.l T4_1.l T5_5.r suffix12311 = some suffix12311 := by decide +kernel

private theorem ok_root_3_1_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.l T4_1.r T5_5.l suffix12311 = some suffix12361 := by decide +kernel

private theorem ok_root_3_1_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.l T4_1.r T5_5.r suffix12361 = some suffix12363 := by decide +kernel

private theorem ok_root_3_1_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.r T4_1.l T5_5.l suffix12363 = some suffix12363 := by decide +kernel

private theorem ok_root_3_1_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.r T4_1.l T5_5.r suffix12363 = some suffix12363 := by decide +kernel

private theorem ok_root_3_1_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.r T4_1.r T5_5.l suffix12363 = some suffix12364 := by decide +kernel

private theorem ok_root_3_1_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.r T4_1.r T5_5.r suffix12364 = some suffix12364 := by decide +kernel

private theorem ok_root_3_1_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.l T4_1.l T5_5.l suffix12364 = some suffix12364 := by decide +kernel

private theorem ok_root_3_1_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.l T4_1.l T5_5.r suffix12364 = some suffix12364 := by decide +kernel

private theorem ok_root_3_1_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.l T4_1.r T5_5.l suffix12364 = some suffix12530 := by decide +kernel

private theorem ok_root_3_1_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.l T4_1.r T5_5.r suffix12530 = some suffix12545 := by decide +kernel

private theorem ok_root_3_1_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.r T4_1.l T5_5.l suffix12545 = some suffix12545 := by decide +kernel

private theorem ok_root_3_1_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.r T4_1.l T5_5.r suffix12545 = some suffix12545 := by decide +kernel

private theorem ok_root_3_1_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.r T4_1.r T5_5.l suffix12545 = some suffix12549 := by decide +kernel

private theorem ok_root_3_1_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.r T4_1.r T5_5.r suffix12549 = some suffix12552 := by decide +kernel

private theorem ok_root_3_1_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_3.v).add T4_1.v).add T5_5.v) T1_0 T2_9 T3_3 T4_1 T5_5 suffix12088 = some suffix12552 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_3 T4_1 T5_5 suffix12089 = some suffix12552
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12311)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12089)
            · exact ok_root_3_1_5_b0
            · exact ok_root_3_1_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12141)
            · exact ok_root_3_1_5_b2
            · exact ok_root_3_1_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
            · exact ok_root_3_1_5_b4
            · exact ok_root_3_1_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
            · exact ok_root_3_1_5_b6
            · exact ok_root_3_1_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12309)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12144)
            · exact ok_root_3_1_5_b8
            · exact ok_root_3_1_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12295)
            · exact ok_root_3_1_5_b10
            · exact ok_root_3_1_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12309)
            · exact ok_root_3_1_5_b12
            · exact ok_root_3_1_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12310)
            · exact ok_root_3_1_5_b14
            · exact ok_root_3_1_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12364)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12363)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12311)
            · exact ok_root_3_1_5_b16
            · exact ok_root_3_1_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12361)
            · exact ok_root_3_1_5_b18
            · exact ok_root_3_1_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12363)
            · exact ok_root_3_1_5_b20
            · exact ok_root_3_1_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12364)
            · exact ok_root_3_1_5_b22
            · exact ok_root_3_1_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12545)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12364)
            · exact ok_root_3_1_5_b24
            · exact ok_root_3_1_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12530)
            · exact ok_root_3_1_5_b26
            · exact ok_root_3_1_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12545)
            · exact ok_root_3_1_5_b28
            · exact ok_root_3_1_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12549)
            · exact ok_root_3_1_5_b30
            · exact ok_root_3_1_5_b31

private theorem ok_root_3_1_6 : run_root_3_1 T5_6 suffix12552 = some suffix12555 := by decide +kernel

private theorem ok_root_3_1_7 : run_root_3_1 T5_7 suffix12555 = some suffix12556 := by decide +kernel

private theorem ok_root_3_1_8 : run_root_3_1 T5_8 suffix12556 = some suffix12556 := by decide +kernel

private theorem ok_root_3_1_9 : run_root_3_1 T5_9 suffix12556 = some suffix12556 := by decide +kernel

private theorem ok_root_3_1_10 : run_root_3_1 T5_10 suffix12556 = some suffix12556 := by decide +kernel

private theorem ok_root_3_1_11 : run_root_3_1 T5_11 suffix12556 = some suffix12556 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix12009 = some suffix12556 := by
  have h12 : allH [] run_root_3_1 suffix12556 = some suffix12556 := rfl
  have h11 := prepend (f := run_root_3_1) ok_root_3_1_11 h12
  have h10 := prepend (f := run_root_3_1) ok_root_3_1_10 h11
  have h9 := prepend (f := run_root_3_1) ok_root_3_1_9 h10
  have h8 := prepend (f := run_root_3_1) ok_root_3_1_8 h9
  have h7 := prepend (f := run_root_3_1) ok_root_3_1_7 h8
  have h6 := prepend (f := run_root_3_1) ok_root_3_1_6 h7
  have h5 := prepend (f := run_root_3_1) ok_root_3_1_5 h6
  have h4 := prepend (f := run_root_3_1) ok_root_3_1_4 h5
  have h3 := prepend (f := run_root_3_1) ok_root_3_1_3 h4
  have h2 := prepend (f := run_root_3_1) ok_root_3_1_2 h3
  have h1 := prepend (f := run_root_3_1) ok_root_3_1_1 h2
  have h0 := prepend (f := run_root_3_1) ok_root_3_1_0 h1
  exact h0

private noncomputable def run_root_3_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_3.v).add T4_2.v).add v.v) T1_0 T2_9 T3_3 T4_2 v

private theorem ok_root_3_2_0 : run_root_3_2 T5_0 suffix12556 = some suffix12556 := by decide +kernel

private theorem ok_root_3_2_1 : run_root_3_2 T5_1 suffix12556 = some suffix12556 := by decide +kernel

private theorem ok_root_3_2_2 : run_root_3_2 T5_2 suffix12556 = some suffix12556 := by decide +kernel

private theorem ok_root_3_2_3 : run_root_3_2 T5_3 suffix12556 = some suffix12556 := by decide +kernel

private theorem ok_root_3_2_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_3.l T4_2.l T5_4.l suffix12557 = some suffix12557 := by decide +kernel

private theorem ok_root_3_2_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_3.l T4_2.l T5_4.r suffix12557 = some suffix12595 := by decide +kernel

private theorem ok_root_3_2_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_3.l T4_2.r T5_4.l suffix12595 = some suffix12595 := by decide +kernel

private theorem ok_root_3_2_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_3.l T4_2.r T5_4.r suffix12595 = some suffix12596 := by decide +kernel

private theorem ok_root_3_2_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_3.r T4_2.l T5_4.l suffix12596 = some suffix12596 := by decide +kernel

private theorem ok_root_3_2_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_3.r T4_2.l T5_4.r suffix12596 = some suffix12596 := by decide +kernel

private theorem ok_root_3_2_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_3.r T4_2.r T5_4.l suffix12596 = some suffix12596 := by decide +kernel

private theorem ok_root_3_2_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_3.r T4_2.r T5_4.r suffix12596 = some suffix12596 := by decide +kernel

private theorem ok_root_3_2_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.r T3_3.l T4_2.l T5_4.l suffix12596 = some suffix12596 := by decide +kernel

private theorem ok_root_3_2_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.r T3_3.l T4_2.l T5_4.r suffix12596 = some suffix12635 := by decide +kernel

private theorem ok_root_3_2_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.r T3_3.l T4_2.r T5_4.l suffix12635 = some suffix12635 := by decide +kernel

private theorem ok_root_3_2_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.r T3_3.l T4_2.r T5_4.r suffix12635 = some suffix12636 := by decide +kernel

private theorem ok_root_3_2_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.r T3_3.r T4_2.l T5_4.l suffix12636 = some suffix12636 := by decide +kernel

private theorem ok_root_3_2_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.r T3_3.r T4_2.l T5_4.r suffix12636 = some suffix12636 := by decide +kernel

private theorem ok_root_3_2_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.r T3_3.r T4_2.r T5_4.l suffix12636 = some suffix12636 := by decide +kernel

private theorem ok_root_3_2_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.r T3_3.r T4_2.r T5_4.r suffix12636 = some suffix12636 := by decide +kernel

private theorem ok_root_3_2_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.l T3_3.l T4_2.l T5_4.l suffix12636 = some suffix12637 := by decide +kernel

private theorem ok_root_3_2_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.l T3_3.l T4_2.l T5_4.r suffix12637 = some suffix12783 := by decide +kernel

private theorem ok_root_3_2_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.l T3_3.l T4_2.r T5_4.l suffix12783 = some suffix12783 := by decide +kernel

private theorem ok_root_3_2_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.l T3_3.l T4_2.r T5_4.r suffix12783 = some suffix12796 := by decide +kernel

private theorem ok_root_3_2_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.l T3_3.r T4_2.l T5_4.l suffix12796 = some suffix12796 := by decide +kernel

private theorem ok_root_3_2_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.l T3_3.r T4_2.l T5_4.r suffix12796 = some suffix12797 := by decide +kernel

private theorem ok_root_3_2_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.l T3_3.r T4_2.r T5_4.l suffix12797 = some suffix12797 := by decide +kernel

private theorem ok_root_3_2_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.l T3_3.r T4_2.r T5_4.r suffix12797 = some suffix12797 := by decide +kernel

private theorem ok_root_3_2_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.r T3_3.l T4_2.l T5_4.l suffix12797 = some suffix12797 := by decide +kernel

private theorem ok_root_3_2_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.r T3_3.l T4_2.l T5_4.r suffix12797 = some suffix12953 := by decide +kernel

private theorem ok_root_3_2_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.r T3_3.l T4_2.r T5_4.l suffix12953 = some suffix12953 := by decide +kernel

private theorem ok_root_3_2_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.r T3_3.l T4_2.r T5_4.r suffix12953 = some suffix12985 := by decide +kernel

private theorem ok_root_3_2_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.r T3_3.r T4_2.l T5_4.l suffix12985 = some suffix12985 := by decide +kernel

private theorem ok_root_3_2_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.r T3_3.r T4_2.l T5_4.r suffix12985 = some suffix12987 := by decide +kernel

private theorem ok_root_3_2_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.r T3_3.r T4_2.r T5_4.l suffix12987 = some suffix12987 := by decide +kernel

private theorem ok_root_3_2_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.r T3_3.r T4_2.r T5_4.r suffix12987 = some suffix12988 := by decide +kernel

private theorem ok_root_3_2_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_3.v).add T4_2.v).add T5_4.v) T1_0 T2_9 T3_3 T4_2 T5_4 suffix12556 = some suffix12988 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_3 T4_2 T5_4 suffix12557 = some suffix12988
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12636)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12557)
            · exact ok_root_3_2_4_b0
            · exact ok_root_3_2_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12595)
            · exact ok_root_3_2_4_b2
            · exact ok_root_3_2_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
            · exact ok_root_3_2_4_b4
            · exact ok_root_3_2_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
            · exact ok_root_3_2_4_b6
            · exact ok_root_3_2_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
            · exact ok_root_3_2_4_b8
            · exact ok_root_3_2_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12635)
            · exact ok_root_3_2_4_b10
            · exact ok_root_3_2_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12636)
            · exact ok_root_3_2_4_b12
            · exact ok_root_3_2_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12636)
            · exact ok_root_3_2_4_b14
            · exact ok_root_3_2_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12797)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12637)
            · exact ok_root_3_2_4_b16
            · exact ok_root_3_2_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12783)
            · exact ok_root_3_2_4_b18
            · exact ok_root_3_2_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12796)
            · exact ok_root_3_2_4_b20
            · exact ok_root_3_2_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12797)
            · exact ok_root_3_2_4_b22
            · exact ok_root_3_2_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12985)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12797)
            · exact ok_root_3_2_4_b24
            · exact ok_root_3_2_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12953)
            · exact ok_root_3_2_4_b26
            · exact ok_root_3_2_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12985)
            · exact ok_root_3_2_4_b28
            · exact ok_root_3_2_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12987)
            · exact ok_root_3_2_4_b30
            · exact ok_root_3_2_4_b31

private theorem ok_root_3_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.l T4_2.l T5_5.l suffix12989 = some suffix13106 := by decide +kernel

private theorem ok_root_3_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.l T4_2.l T5_5.r suffix13106 = some suffix13110 := by decide +kernel

private theorem ok_root_3_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.l T4_2.r T5_5.l suffix13110 = some suffix13113 := by decide +kernel

private theorem ok_root_3_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.l T4_2.r T5_5.r suffix13113 = some suffix13114 := by decide +kernel

private theorem ok_root_3_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.r T4_2.l T5_5.l suffix13114 = some suffix13115 := by decide +kernel

private theorem ok_root_3_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.r T4_2.l T5_5.r suffix13115 = some suffix13115 := by decide +kernel

private theorem ok_root_3_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.r T4_2.r T5_5.l suffix13115 = some suffix13115 := by decide +kernel

private theorem ok_root_3_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.r T4_2.r T5_5.r suffix13115 = some suffix13115 := by decide +kernel

private theorem ok_root_3_2_5_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_3.l.l T4_2.l.l T5_5.l.l suffix13116 = some suffix13130 := by decide +kernel

private theorem ok_root_3_2_5_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_3.l.l T4_2.l.l T5_5.l.r suffix13130 = some suffix13131 := by decide +kernel

private theorem ok_root_3_2_5_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_3.l.l T4_2.l.r T5_5.l.l suffix13131 = some suffix13132 := by decide +kernel

private theorem ok_root_3_2_5_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_3.l.l T4_2.l.r T5_5.l.r suffix13132 = some suffix13133 := by decide +kernel

private theorem ok_root_3_2_5_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_3.l.r T4_2.l.l T5_5.l.l suffix13133 = some suffix13134 := by decide +kernel

private theorem ok_root_3_2_5_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_3.l.r T4_2.l.l T5_5.l.r suffix13134 = some suffix13135 := by decide +kernel

private theorem ok_root_3_2_5_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_3.l.r T4_2.l.r T5_5.l.l suffix13135 = some suffix13135 := by decide +kernel

private theorem ok_root_3_2_5_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_3.l.r T4_2.l.r T5_5.l.r suffix13135 = some suffix13135 := by decide +kernel

private theorem ok_root_3_2_5_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_3.l.l T4_2.l.l T5_5.l.l suffix13135 = some suffix13136 := by decide +kernel

private theorem ok_root_3_2_5_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_3.l.l T4_2.l.l T5_5.l.r suffix13136 = some suffix13137 := by decide +kernel

private theorem ok_root_3_2_5_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_3.l.l T4_2.l.r T5_5.l.l suffix13137 = some suffix13138 := by decide +kernel

private theorem ok_root_3_2_5_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_3.l.l T4_2.l.r T5_5.l.r suffix13138 = some suffix13139 := by decide +kernel

private theorem ok_root_3_2_5_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_3.l.r T4_2.l.l T5_5.l.l suffix13139 = some suffix13139 := by decide +kernel

private theorem ok_root_3_2_5_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_3.l.r T4_2.l.l T5_5.l.r suffix13139 = some suffix13140 := by decide +kernel

private theorem ok_root_3_2_5_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_3.l.r T4_2.l.r T5_5.l.l suffix13140 = some suffix13140 := by decide +kernel

private theorem ok_root_3_2_5_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_3.l.r T4_2.l.r T5_5.l.r suffix13140 = some suffix13140 := by decide +kernel

private theorem ok_root_3_2_5_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_3.l.l T4_2.l.l T5_5.l.l suffix13140 = some suffix13173 := by decide +kernel

private theorem ok_root_3_2_5_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_3.l.l T4_2.l.l T5_5.l.r suffix13173 = some suffix13206 := by decide +kernel

private theorem ok_root_3_2_5_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_3.l.l T4_2.l.r T5_5.l.l suffix13206 = some suffix13237 := by decide +kernel

private theorem ok_root_3_2_5_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_3.l.l T4_2.l.r T5_5.l.r suffix13237 = some suffix13270 := by decide +kernel

private theorem ok_root_3_2_5_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_3.l.r T4_2.l.l T5_5.l.l suffix13270 = some suffix13286 := by decide +kernel

private theorem ok_root_3_2_5_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_3.l.r T4_2.l.l T5_5.l.r suffix13286 = some suffix13309 := by decide +kernel

private theorem ok_root_3_2_5_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_3.l.r T4_2.l.r T5_5.l.l suffix13309 = some suffix13319 := by decide +kernel

private theorem ok_root_3_2_5_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_3.l.r T4_2.l.r T5_5.l.r suffix13319 = some suffix13337 := by decide +kernel

private theorem ok_root_3_2_5_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_3.l.l T4_2.l.l T5_5.l.l suffix13337 = some suffix13362 := by decide +kernel

private theorem ok_root_3_2_5_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_3.l.l T4_2.l.l T5_5.l.r suffix13362 = some suffix13395 := by decide +kernel

private theorem ok_root_3_2_5_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_3.l.l T4_2.l.r T5_5.l.l suffix13395 = some suffix13422 := by decide +kernel

private theorem ok_root_3_2_5_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_3.l.l T4_2.l.r T5_5.l.r suffix13422 = some suffix13455 := by decide +kernel

private theorem ok_root_3_2_5_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_3.l.r T4_2.l.l T5_5.l.l suffix13455 = some suffix13462 := by decide +kernel

private theorem ok_root_3_2_5_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_3.l.r T4_2.l.l T5_5.l.r suffix13462 = some suffix13484 := by decide +kernel

private theorem ok_root_3_2_5_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_3.l.r T4_2.l.r T5_5.l.l suffix13484 = some suffix13485 := by decide +kernel

private theorem ok_root_3_2_5_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_3.l.r T4_2.l.r T5_5.l.r suffix13485 = some suffix13507 := by decide +kernel

private theorem ok_root_3_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.l T4_2.l T5_5.l suffix13115 = some suffix13507 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_9.r T3_3.l T4_2.l T5_5.l suffix13116 = some suffix13507
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13140)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13135)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13133)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13130)
            · exact ok_root_3_2_5_b8_b0
            · exact ok_root_3_2_5_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13132)
            · exact ok_root_3_2_5_b8_b2
            · exact ok_root_3_2_5_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13134)
            · exact ok_root_3_2_5_b8_b4
            · exact ok_root_3_2_5_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13135)
            · exact ok_root_3_2_5_b8_b6
            · exact ok_root_3_2_5_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13136)
            · exact ok_root_3_2_5_b8_b8
            · exact ok_root_3_2_5_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13138)
            · exact ok_root_3_2_5_b8_b10
            · exact ok_root_3_2_5_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13139)
            · exact ok_root_3_2_5_b8_b12
            · exact ok_root_3_2_5_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13140)
            · exact ok_root_3_2_5_b8_b14
            · exact ok_root_3_2_5_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13337)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13173)
            · exact ok_root_3_2_5_b8_b16
            · exact ok_root_3_2_5_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13237)
            · exact ok_root_3_2_5_b8_b18
            · exact ok_root_3_2_5_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13286)
            · exact ok_root_3_2_5_b8_b20
            · exact ok_root_3_2_5_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13319)
            · exact ok_root_3_2_5_b8_b22
            · exact ok_root_3_2_5_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13455)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13362)
            · exact ok_root_3_2_5_b8_b24
            · exact ok_root_3_2_5_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13422)
            · exact ok_root_3_2_5_b8_b26
            · exact ok_root_3_2_5_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13462)
            · exact ok_root_3_2_5_b8_b28
            · exact ok_root_3_2_5_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13485)
            · exact ok_root_3_2_5_b8_b30
            · exact ok_root_3_2_5_b8_b31

private theorem ok_root_3_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.l T4_2.l T5_5.r suffix13507 = some suffix13649 := by decide +kernel

private theorem ok_root_3_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.l T4_2.r T5_5.l suffix13649 = some suffix13657 := by decide +kernel

private theorem ok_root_3_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.l T4_2.r T5_5.r suffix13657 = some suffix13658 := by decide +kernel

private theorem ok_root_3_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.r T4_2.l T5_5.l suffix13658 = some suffix13663 := by decide +kernel

private theorem ok_root_3_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.r T4_2.l T5_5.r suffix13663 = some suffix13669 := by decide +kernel

private theorem ok_root_3_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.r T4_2.r T5_5.l suffix13669 = some suffix13670 := by decide +kernel

private theorem ok_root_3_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.r T4_2.r T5_5.r suffix13670 = some suffix13671 := by decide +kernel

private theorem ok_root_3_2_5_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_3.l.l T4_2.l.l T5_5.l.l suffix13672 = some suffix13690 := by decide +kernel

private theorem ok_root_3_2_5_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_3.l.l T4_2.l.l T5_5.l.r suffix13690 = some suffix13691 := by decide +kernel

private theorem ok_root_3_2_5_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_3.l.l T4_2.l.r T5_5.l.l suffix13691 = some suffix13708 := by decide +kernel

private theorem ok_root_3_2_5_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_3.l.l T4_2.l.r T5_5.l.r suffix13708 = some suffix13709 := by decide +kernel

private theorem ok_root_3_2_5_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_3.l.r T4_2.l.l T5_5.l.l suffix13709 = some suffix13710 := by decide +kernel

private theorem ok_root_3_2_5_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_3.l.r T4_2.l.l T5_5.l.r suffix13710 = some suffix13711 := by decide +kernel

private theorem ok_root_3_2_5_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_3.l.r T4_2.l.r T5_5.l.l suffix13711 = some suffix13712 := by decide +kernel

private theorem ok_root_3_2_5_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_3.l.r T4_2.l.r T5_5.l.r suffix13712 = some suffix13713 := by decide +kernel

private theorem ok_root_3_2_5_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_3.l.l T4_2.l.l T5_5.l.l suffix13713 = some suffix13746 := by decide +kernel

private theorem ok_root_3_2_5_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_3.l.l T4_2.l.l T5_5.l.r suffix13746 = some suffix13779 := by decide +kernel

private theorem ok_root_3_2_5_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_3.l.l T4_2.l.r T5_5.l.l suffix13779 = some suffix13812 := by decide +kernel

private theorem ok_root_3_2_5_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_3.l.l T4_2.l.r T5_5.l.r suffix13812 = some suffix13845 := by decide +kernel

private theorem ok_root_3_2_5_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_3.l.r T4_2.l.l T5_5.l.l suffix13845 = some suffix13864 := by decide +kernel

private theorem ok_root_3_2_5_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_3.l.r T4_2.l.l T5_5.l.r suffix13864 = some suffix13881 := by decide +kernel

private theorem ok_root_3_2_5_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_3.l.r T4_2.l.r T5_5.l.l suffix13881 = some suffix13900 := by decide +kernel

private theorem ok_root_3_2_5_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_3.l.r T4_2.l.r T5_5.l.r suffix13900 = some suffix13922 := by decide +kernel

private theorem ok_root_3_2_5_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_3.l.l T4_2.l.l T5_5.l.l suffix13922 = some suffix13923 := by decide +kernel

private theorem ok_root_3_2_5_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_3.l.l T4_2.l.l T5_5.l.r suffix13923 = some suffix13924 := by decide +kernel

private theorem ok_root_3_2_5_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_3.l.l T4_2.l.r T5_5.l.l suffix13924 = some suffix13925 := by decide +kernel

private theorem ok_root_3_2_5_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_3.l.l T4_2.l.r T5_5.l.r suffix13925 = some suffix13926 := by decide +kernel

private theorem ok_root_3_2_5_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_3.l.r T4_2.l.l T5_5.l.l suffix13926 = some suffix13927 := by decide +kernel

private theorem ok_root_3_2_5_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_3.l.r T4_2.l.l T5_5.l.r suffix13927 = some suffix13927 := by decide +kernel

private theorem ok_root_3_2_5_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_3.l.r T4_2.l.r T5_5.l.l suffix13927 = some suffix13928 := by decide +kernel

private theorem ok_root_3_2_5_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_3.l.r T4_2.l.r T5_5.l.r suffix13928 = some suffix13929 := by decide +kernel

private theorem ok_root_3_2_5_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_3.l.l T4_2.l.l T5_5.l.l suffix13929 = some suffix13959 := by decide +kernel

private theorem ok_root_3_2_5_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_3.l.l T4_2.l.l T5_5.l.r suffix13959 = some suffix13988 := by decide +kernel

private theorem ok_root_3_2_5_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_3.l.l T4_2.l.r T5_5.l.l suffix13988 = some suffix14021 := by decide +kernel

private theorem ok_root_3_2_5_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_3.l.l T4_2.l.r T5_5.l.r suffix14021 = some suffix14054 := by decide +kernel

private theorem ok_root_3_2_5_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_3.l.r T4_2.l.l T5_5.l.l suffix14054 = some suffix14068 := by decide +kernel

private theorem ok_root_3_2_5_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_3.l.r T4_2.l.l T5_5.l.r suffix14068 = some suffix14069 := by decide +kernel

private theorem ok_root_3_2_5_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_3.l.r T4_2.l.r T5_5.l.l suffix14069 = some suffix14097 := by decide +kernel

private theorem ok_root_3_2_5_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_3.l.r T4_2.l.r T5_5.l.r suffix14097 = some suffix14125 := by decide +kernel

private theorem ok_root_3_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.l T4_2.l T5_5.l suffix13671 = some suffix14125 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.l T3_3.l T4_2.l T5_5.l suffix13672 = some suffix14125
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13922)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13713)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13709)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13690)
            · exact ok_root_3_2_5_b16_b0
            · exact ok_root_3_2_5_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13708)
            · exact ok_root_3_2_5_b16_b2
            · exact ok_root_3_2_5_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13710)
            · exact ok_root_3_2_5_b16_b4
            · exact ok_root_3_2_5_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13712)
            · exact ok_root_3_2_5_b16_b6
            · exact ok_root_3_2_5_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13746)
            · exact ok_root_3_2_5_b16_b8
            · exact ok_root_3_2_5_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13812)
            · exact ok_root_3_2_5_b16_b10
            · exact ok_root_3_2_5_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13864)
            · exact ok_root_3_2_5_b16_b12
            · exact ok_root_3_2_5_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13900)
            · exact ok_root_3_2_5_b16_b14
            · exact ok_root_3_2_5_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13929)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13923)
            · exact ok_root_3_2_5_b16_b16
            · exact ok_root_3_2_5_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13925)
            · exact ok_root_3_2_5_b16_b18
            · exact ok_root_3_2_5_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13927)
            · exact ok_root_3_2_5_b16_b20
            · exact ok_root_3_2_5_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13928)
            · exact ok_root_3_2_5_b16_b22
            · exact ok_root_3_2_5_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14054)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13959)
            · exact ok_root_3_2_5_b16_b24
            · exact ok_root_3_2_5_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14021)
            · exact ok_root_3_2_5_b16_b26
            · exact ok_root_3_2_5_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14068)
            · exact ok_root_3_2_5_b16_b28
            · exact ok_root_3_2_5_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14097)
            · exact ok_root_3_2_5_b16_b30
            · exact ok_root_3_2_5_b16_b31

private theorem ok_root_3_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.l T4_2.l T5_5.r suffix14125 = some suffix14134 := by decide +kernel

private theorem ok_root_3_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.l T4_2.r T5_5.l suffix14134 = some suffix14288 := by decide +kernel

private theorem ok_root_3_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.l T4_2.r T5_5.r suffix14288 = some suffix14295 := by decide +kernel

private theorem ok_root_3_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.r T4_2.l T5_5.l suffix14295 = some suffix14303 := by decide +kernel

private theorem ok_root_3_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.r T4_2.l T5_5.r suffix14303 = some suffix14305 := by decide +kernel

private theorem ok_root_3_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.r T4_2.r T5_5.l suffix14305 = some suffix14309 := by decide +kernel

private theorem ok_root_3_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.r T4_2.r T5_5.r suffix14309 = some suffix14310 := by decide +kernel

private theorem ok_root_3_2_5_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.l.l T5_5.l.l suffix14311 = some suffix14344 := by decide +kernel

private theorem ok_root_3_2_5_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.l.l T5_5.l.r suffix14344 = some suffix14377 := by decide +kernel

private theorem ok_root_3_2_5_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.l.r T5_5.l.l suffix14377 = some suffix14410 := by decide +kernel

private theorem ok_root_3_2_5_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.l.r T5_5.l.r suffix14410 = some suffix14443 := by decide +kernel

private theorem ok_root_3_2_5_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.l.l T5_5.l.l suffix14443 = some suffix14475 := by decide +kernel

private theorem ok_root_3_2_5_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.l.l T5_5.l.r suffix14475 = some suffix14508 := by decide +kernel

private theorem ok_root_3_2_5_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.l.r T5_5.l.l suffix14508 = some suffix14539 := by decide +kernel

private theorem ok_root_3_2_5_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.l.r T5_5.l.r suffix14539 = some suffix14572 := by decide +kernel

private theorem ok_root_3_2_5_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.l.l T5_5.l.l suffix14572 = some suffix14605 := by decide +kernel

private theorem ok_root_3_2_5_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.l.l T5_5.l.r suffix14605 = some suffix14638 := by decide +kernel

private theorem ok_root_3_2_5_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.l.r T5_5.l.l suffix14638 = some suffix14671 := by decide +kernel

private theorem ok_root_3_2_5_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.l.r T5_5.l.r suffix14671 = some suffix14704 := by decide +kernel

private theorem ok_root_3_2_5_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.l.l T5_5.l.l suffix14704 = some suffix14731 := by decide +kernel

private theorem ok_root_3_2_5_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.l.l T5_5.l.r suffix14731 = some suffix14764 := by decide +kernel

private theorem ok_root_3_2_5_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.l.r T5_5.l.l suffix14764 = some suffix14794 := by decide +kernel

private theorem ok_root_3_2_5_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.l.r T5_5.l.r suffix14794 = some suffix14827 := by decide +kernel

private theorem ok_root_3_2_5_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.l.l T5_5.l.l suffix14827 = some suffix14860 := by decide +kernel

private theorem ok_root_3_2_5_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.l.l T5_5.l.r suffix14860 = some suffix14893 := by decide +kernel

private theorem ok_root_3_2_5_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.l.r T5_5.l.l suffix14893 = some suffix14926 := by decide +kernel

private theorem ok_root_3_2_5_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.l.r T5_5.l.r suffix14926 = some suffix14959 := by decide +kernel

private theorem ok_root_3_2_5_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.l.l T5_5.l.l suffix14959 = some suffix14990 := by decide +kernel

private theorem ok_root_3_2_5_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.l.l T5_5.l.r suffix14990 = some suffix15023 := by decide +kernel

private theorem ok_root_3_2_5_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.l.r T5_5.l.l suffix15023 = some suffix15056 := by decide +kernel

private theorem ok_root_3_2_5_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.l.r T5_5.l.r suffix15056 = some suffix15089 := by decide +kernel

private theorem ok_root_3_2_5_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.l.l T5_5.l.l suffix15089 = some suffix15122 := by decide +kernel

private theorem ok_root_3_2_5_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.l.l T5_5.l.r suffix15122 = some suffix15155 := by decide +kernel

private theorem ok_root_3_2_5_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.l.r T5_5.l.l suffix15155 = some suffix15188 := by decide +kernel

private theorem ok_root_3_2_5_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.l.r T5_5.l.r suffix15188 = some suffix15221 := by decide +kernel

private theorem ok_root_3_2_5_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.l.l T5_5.l.l suffix15221 = some suffix15251 := by decide +kernel

private theorem ok_root_3_2_5_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.l.l T5_5.l.r suffix15251 = some suffix15284 := by decide +kernel

private theorem ok_root_3_2_5_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.l.r T5_5.l.l suffix15284 = some suffix15317 := by decide +kernel

private theorem ok_root_3_2_5_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.l.r T5_5.l.r suffix15317 = some suffix15350 := by decide +kernel

private theorem ok_root_3_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.l T4_2.l T5_5.l suffix14310 = some suffix15350 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_3.l T4_2.l T5_5.l suffix14311 = some suffix15350
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14827)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14572)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14443)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14344)
            · exact ok_root_3_2_5_b24_b0
            · exact ok_root_3_2_5_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14410)
            · exact ok_root_3_2_5_b24_b2
            · exact ok_root_3_2_5_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14475)
            · exact ok_root_3_2_5_b24_b4
            · exact ok_root_3_2_5_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14539)
            · exact ok_root_3_2_5_b24_b6
            · exact ok_root_3_2_5_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14704)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14605)
            · exact ok_root_3_2_5_b24_b8
            · exact ok_root_3_2_5_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14671)
            · exact ok_root_3_2_5_b24_b10
            · exact ok_root_3_2_5_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14731)
            · exact ok_root_3_2_5_b24_b12
            · exact ok_root_3_2_5_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14794)
            · exact ok_root_3_2_5_b24_b14
            · exact ok_root_3_2_5_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15089)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14860)
            · exact ok_root_3_2_5_b24_b16
            · exact ok_root_3_2_5_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14926)
            · exact ok_root_3_2_5_b24_b18
            · exact ok_root_3_2_5_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14990)
            · exact ok_root_3_2_5_b24_b20
            · exact ok_root_3_2_5_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15056)
            · exact ok_root_3_2_5_b24_b22
            · exact ok_root_3_2_5_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15122)
            · exact ok_root_3_2_5_b24_b24
            · exact ok_root_3_2_5_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15188)
            · exact ok_root_3_2_5_b24_b26
            · exact ok_root_3_2_5_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15251)
            · exact ok_root_3_2_5_b24_b28
            · exact ok_root_3_2_5_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15317)
            · exact ok_root_3_2_5_b24_b30
            · exact ok_root_3_2_5_b24_b31

private theorem ok_root_3_2_5_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.l.l T5_5.r.l suffix15351 = some suffix15384 := by decide +kernel

private theorem ok_root_3_2_5_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.l.l T5_5.r.r suffix15384 = some suffix15385 := by decide +kernel

private theorem ok_root_3_2_5_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.l.r T5_5.r.l suffix15385 = some suffix15418 := by decide +kernel

private theorem ok_root_3_2_5_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.l.r T5_5.r.r suffix15418 = some suffix15419 := by decide +kernel

private theorem ok_root_3_2_5_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.l.l T5_5.r.l suffix15419 = some suffix15448 := by decide +kernel

private theorem ok_root_3_2_5_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.l.l T5_5.r.r suffix15448 = some suffix15449 := by decide +kernel

private theorem ok_root_3_2_5_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.l.r T5_5.r.l suffix15449 = some suffix15480 := by decide +kernel

private theorem ok_root_3_2_5_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.l.r T5_5.r.r suffix15480 = some suffix15481 := by decide +kernel

private theorem ok_root_3_2_5_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.l.l T5_5.r.l suffix15481 = some suffix15514 := by decide +kernel

private theorem ok_root_3_2_5_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.l.l T5_5.r.r suffix15514 = some suffix15515 := by decide +kernel

private theorem ok_root_3_2_5_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.l.r T5_5.r.l suffix15515 = some suffix15548 := by decide +kernel

private theorem ok_root_3_2_5_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.l.r T5_5.r.r suffix15548 = some suffix15580 := by decide +kernel

private theorem ok_root_3_2_5_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.l.l T5_5.r.l suffix15580 = some suffix15613 := by decide +kernel

private theorem ok_root_3_2_5_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.l.l T5_5.r.r suffix15613 = some suffix15614 := by decide +kernel

private theorem ok_root_3_2_5_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.l.r T5_5.r.l suffix15614 = some suffix15647 := by decide +kernel

private theorem ok_root_3_2_5_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.l.r T5_5.r.r suffix15647 = some suffix15648 := by decide +kernel

private theorem ok_root_3_2_5_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.l.l T5_5.r.l suffix15648 = some suffix15679 := by decide +kernel

private theorem ok_root_3_2_5_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.l.l T5_5.r.r suffix15679 = some suffix15680 := by decide +kernel

private theorem ok_root_3_2_5_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.l.r T5_5.r.l suffix15680 = some suffix15713 := by decide +kernel

private theorem ok_root_3_2_5_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.l.r T5_5.r.r suffix15713 = some suffix15714 := by decide +kernel

private theorem ok_root_3_2_5_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.l.l T5_5.r.l suffix15714 = some suffix15740 := by decide +kernel

private theorem ok_root_3_2_5_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.l.l T5_5.r.r suffix15740 = some suffix15741 := by decide +kernel

private theorem ok_root_3_2_5_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.l.r T5_5.r.l suffix15741 = some suffix15774 := by decide +kernel

private theorem ok_root_3_2_5_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.l.r T5_5.r.r suffix15774 = some suffix15775 := by decide +kernel

private theorem ok_root_3_2_5_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.l.l T5_5.r.l suffix15775 = some suffix15808 := by decide +kernel

private theorem ok_root_3_2_5_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.l.l T5_5.r.r suffix15808 = some suffix15809 := by decide +kernel

private theorem ok_root_3_2_5_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.l.r T5_5.r.l suffix15809 = some suffix15842 := by decide +kernel

private theorem ok_root_3_2_5_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.l.r T5_5.r.r suffix15842 = some suffix15874 := by decide +kernel

private theorem ok_root_3_2_5_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.l.l T5_5.r.l suffix15874 = some suffix15907 := by decide +kernel

private theorem ok_root_3_2_5_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.l.l T5_5.r.r suffix15907 = some suffix15908 := by decide +kernel

private theorem ok_root_3_2_5_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.l.r T5_5.r.l suffix15908 = some suffix15941 := by decide +kernel

private theorem ok_root_3_2_5_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.l.r T5_5.r.r suffix15941 = some suffix15974 := by decide +kernel

private theorem ok_root_3_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.l T4_2.l T5_5.r suffix15350 = some suffix15974 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_3.l T4_2.l T5_5.r suffix15351 = some suffix15974
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15648)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15481)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15419)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15384)
            · exact ok_root_3_2_5_b25_b0
            · exact ok_root_3_2_5_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15418)
            · exact ok_root_3_2_5_b25_b2
            · exact ok_root_3_2_5_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15448)
            · exact ok_root_3_2_5_b25_b4
            · exact ok_root_3_2_5_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15480)
            · exact ok_root_3_2_5_b25_b6
            · exact ok_root_3_2_5_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15580)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15514)
            · exact ok_root_3_2_5_b25_b8
            · exact ok_root_3_2_5_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15548)
            · exact ok_root_3_2_5_b25_b10
            · exact ok_root_3_2_5_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15613)
            · exact ok_root_3_2_5_b25_b12
            · exact ok_root_3_2_5_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15647)
            · exact ok_root_3_2_5_b25_b14
            · exact ok_root_3_2_5_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15775)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15714)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15679)
            · exact ok_root_3_2_5_b25_b16
            · exact ok_root_3_2_5_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15713)
            · exact ok_root_3_2_5_b25_b18
            · exact ok_root_3_2_5_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15740)
            · exact ok_root_3_2_5_b25_b20
            · exact ok_root_3_2_5_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15774)
            · exact ok_root_3_2_5_b25_b22
            · exact ok_root_3_2_5_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15874)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15808)
            · exact ok_root_3_2_5_b25_b24
            · exact ok_root_3_2_5_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15842)
            · exact ok_root_3_2_5_b25_b26
            · exact ok_root_3_2_5_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15907)
            · exact ok_root_3_2_5_b25_b28
            · exact ok_root_3_2_5_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15941)
            · exact ok_root_3_2_5_b25_b30
            · exact ok_root_3_2_5_b25_b31

private theorem ok_root_3_2_5_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.r.l T5_5.l.l suffix15975 = some suffix16007 := by decide +kernel

private theorem ok_root_3_2_5_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.r.l T5_5.l.r suffix16007 = some suffix16040 := by decide +kernel

private theorem ok_root_3_2_5_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.r.r T5_5.l.l suffix16040 = some suffix16041 := by decide +kernel

private theorem ok_root_3_2_5_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.r.r T5_5.l.r suffix16041 = some suffix16042 := by decide +kernel

private theorem ok_root_3_2_5_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.r.l T5_5.l.l suffix16042 = some suffix16053 := by decide +kernel

private theorem ok_root_3_2_5_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.r.l T5_5.l.r suffix16053 = some suffix16082 := by decide +kernel

private theorem ok_root_3_2_5_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.r.r T5_5.l.l suffix16082 = some suffix16083 := by decide +kernel

private theorem ok_root_3_2_5_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.r.r T5_5.l.r suffix16083 = some suffix16084 := by decide +kernel

private theorem ok_root_3_2_5_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.r.l T5_5.l.l suffix16084 = some suffix16114 := by decide +kernel

private theorem ok_root_3_2_5_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.r.l T5_5.l.r suffix16114 = some suffix16147 := by decide +kernel

private theorem ok_root_3_2_5_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.r.r T5_5.l.l suffix16147 = some suffix16148 := by decide +kernel

private theorem ok_root_3_2_5_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.r.r T5_5.l.r suffix16148 = some suffix16149 := by decide +kernel

private theorem ok_root_3_2_5_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.r.l T5_5.l.l suffix16149 = some suffix16165 := by decide +kernel

private theorem ok_root_3_2_5_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.r.l T5_5.l.r suffix16165 = some suffix16196 := by decide +kernel

private theorem ok_root_3_2_5_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.r.r T5_5.l.l suffix16196 = some suffix16197 := by decide +kernel

private theorem ok_root_3_2_5_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.r.r T5_5.l.r suffix16197 = some suffix16198 := by decide +kernel

private theorem ok_root_3_2_5_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.r.l T5_5.l.l suffix16198 = some suffix16231 := by decide +kernel

private theorem ok_root_3_2_5_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.r.l T5_5.l.r suffix16231 = some suffix16264 := by decide +kernel

private theorem ok_root_3_2_5_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.r.r T5_5.l.l suffix16264 = some suffix16265 := by decide +kernel

private theorem ok_root_3_2_5_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.r.r T5_5.l.r suffix16265 = some suffix16266 := by decide +kernel

private theorem ok_root_3_2_5_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.r.l T5_5.l.l suffix16266 = some suffix16297 := by decide +kernel

private theorem ok_root_3_2_5_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.r.l T5_5.l.r suffix16297 = some suffix16330 := by decide +kernel

private theorem ok_root_3_2_5_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.r.r T5_5.l.l suffix16330 = some suffix16331 := by decide +kernel

private theorem ok_root_3_2_5_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.r.r T5_5.l.r suffix16331 = some suffix16355 := by decide +kernel

private theorem ok_root_3_2_5_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.r.l T5_5.l.l suffix16355 = some suffix16388 := by decide +kernel

private theorem ok_root_3_2_5_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.r.l T5_5.l.r suffix16388 = some suffix16421 := by decide +kernel

private theorem ok_root_3_2_5_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.r.r T5_5.l.l suffix16421 = some suffix16422 := by decide +kernel

private theorem ok_root_3_2_5_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.r.r T5_5.l.r suffix16422 = some suffix16452 := by decide +kernel

private theorem ok_root_3_2_5_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.r.l T5_5.l.l suffix16452 = some suffix16484 := by decide +kernel

private theorem ok_root_3_2_5_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.r.l T5_5.l.r suffix16484 = some suffix16517 := by decide +kernel

private theorem ok_root_3_2_5_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.r.r T5_5.l.l suffix16517 = some suffix16518 := by decide +kernel

private theorem ok_root_3_2_5_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.r.r T5_5.l.r suffix16518 = some suffix16546 := by decide +kernel

private theorem ok_root_3_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.l T4_2.r T5_5.l suffix15974 = some suffix16546 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_3.l T4_2.r T5_5.l suffix15975 = some suffix16546
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16198)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16084)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16007)
            · exact ok_root_3_2_5_b26_b0
            · exact ok_root_3_2_5_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16041)
            · exact ok_root_3_2_5_b26_b2
            · exact ok_root_3_2_5_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16053)
            · exact ok_root_3_2_5_b26_b4
            · exact ok_root_3_2_5_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16083)
            · exact ok_root_3_2_5_b26_b6
            · exact ok_root_3_2_5_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16149)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16114)
            · exact ok_root_3_2_5_b26_b8
            · exact ok_root_3_2_5_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16148)
            · exact ok_root_3_2_5_b26_b10
            · exact ok_root_3_2_5_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16165)
            · exact ok_root_3_2_5_b26_b12
            · exact ok_root_3_2_5_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16197)
            · exact ok_root_3_2_5_b26_b14
            · exact ok_root_3_2_5_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16355)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16266)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16231)
            · exact ok_root_3_2_5_b26_b16
            · exact ok_root_3_2_5_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16265)
            · exact ok_root_3_2_5_b26_b18
            · exact ok_root_3_2_5_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16297)
            · exact ok_root_3_2_5_b26_b20
            · exact ok_root_3_2_5_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16331)
            · exact ok_root_3_2_5_b26_b22
            · exact ok_root_3_2_5_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16388)
            · exact ok_root_3_2_5_b26_b24
            · exact ok_root_3_2_5_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16422)
            · exact ok_root_3_2_5_b26_b26
            · exact ok_root_3_2_5_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16484)
            · exact ok_root_3_2_5_b26_b28
            · exact ok_root_3_2_5_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16518)
            · exact ok_root_3_2_5_b26_b30
            · exact ok_root_3_2_5_b26_b31

private theorem ok_root_3_2_5_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.r.l T5_5.r.l suffix16547 = some suffix16548 := by decide +kernel

private theorem ok_root_3_2_5_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.r.l T5_5.r.r suffix16548 = some suffix16549 := by decide +kernel

private theorem ok_root_3_2_5_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.r.r T5_5.r.l suffix16549 = some suffix16550 := by decide +kernel

private theorem ok_root_3_2_5_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_3.l.l T4_2.r.r T5_5.r.r suffix16550 = some suffix16550 := by decide +kernel

private theorem ok_root_3_2_5_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.r.l T5_5.r.l suffix16550 = some suffix16551 := by decide +kernel

private theorem ok_root_3_2_5_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.r.l T5_5.r.r suffix16551 = some suffix16552 := by decide +kernel

private theorem ok_root_3_2_5_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.r.r T5_5.r.l suffix16552 = some suffix16553 := by decide +kernel

private theorem ok_root_3_2_5_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_3.l.r T4_2.r.r T5_5.r.r suffix16553 = some suffix16553 := by decide +kernel

private theorem ok_root_3_2_5_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.r.l T5_5.r.l suffix16553 = some suffix16586 := by decide +kernel

private theorem ok_root_3_2_5_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.r.l T5_5.r.r suffix16586 = some suffix16587 := by decide +kernel

private theorem ok_root_3_2_5_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.r.r T5_5.r.l suffix16587 = some suffix16588 := by decide +kernel

private theorem ok_root_3_2_5_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_3.l.l T4_2.r.r T5_5.r.r suffix16588 = some suffix16589 := by decide +kernel

private theorem ok_root_3_2_5_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.r.l T5_5.r.l suffix16589 = some suffix16620 := by decide +kernel

private theorem ok_root_3_2_5_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.r.l T5_5.r.r suffix16620 = some suffix16621 := by decide +kernel

private theorem ok_root_3_2_5_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.r.r T5_5.r.l suffix16621 = some suffix16622 := by decide +kernel

private theorem ok_root_3_2_5_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_3.l.r T4_2.r.r T5_5.r.r suffix16622 = some suffix16623 := by decide +kernel

private theorem ok_root_3_2_5_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.r.l T5_5.r.l suffix16623 = some suffix16656 := by decide +kernel

private theorem ok_root_3_2_5_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.r.l T5_5.r.r suffix16656 = some suffix16657 := by decide +kernel

private theorem ok_root_3_2_5_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.r.r T5_5.r.l suffix16657 = some suffix16658 := by decide +kernel

private theorem ok_root_3_2_5_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.l T3_3.l.l T4_2.r.r T5_5.r.r suffix16658 = some suffix16659 := by decide +kernel

private theorem ok_root_3_2_5_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.r.l T5_5.r.l suffix16659 = some suffix16691 := by decide +kernel

private theorem ok_root_3_2_5_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.r.l T5_5.r.r suffix16691 = some suffix16692 := by decide +kernel

private theorem ok_root_3_2_5_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.r.r T5_5.r.l suffix16692 = some suffix16693 := by decide +kernel

private theorem ok_root_3_2_5_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.l T3_3.l.r T4_2.r.r T5_5.r.r suffix16693 = some suffix16694 := by decide +kernel

private theorem ok_root_3_2_5_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.r.l T5_5.r.l suffix16694 = some suffix16727 := by decide +kernel

private theorem ok_root_3_2_5_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.r.l T5_5.r.r suffix16727 = some suffix16753 := by decide +kernel

private theorem ok_root_3_2_5_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.r.r T5_5.r.l suffix16753 = some suffix16778 := by decide +kernel

private theorem ok_root_3_2_5_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.r T3_3.l.l T4_2.r.r T5_5.r.r suffix16778 = some suffix16779 := by decide +kernel

private theorem ok_root_3_2_5_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.r.l T5_5.r.l suffix16779 = some suffix16812 := by decide +kernel

private theorem ok_root_3_2_5_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.r.l T5_5.r.r suffix16812 = some suffix16844 := by decide +kernel

private theorem ok_root_3_2_5_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.r.r T5_5.r.l suffix16844 = some suffix16871 := by decide +kernel

private theorem ok_root_3_2_5_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_9.r.r T3_3.l.r T4_2.r.r T5_5.r.r suffix16871 = some suffix16872 := by decide +kernel

private theorem ok_root_3_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.l T4_2.r T5_5.r suffix16546 = some suffix16872 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_3.l T4_2.r T5_5.r suffix16547 = some suffix16872
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16623)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16553)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16550)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16548)
            · exact ok_root_3_2_5_b27_b0
            · exact ok_root_3_2_5_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16550)
            · exact ok_root_3_2_5_b27_b2
            · exact ok_root_3_2_5_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16551)
            · exact ok_root_3_2_5_b27_b4
            · exact ok_root_3_2_5_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16553)
            · exact ok_root_3_2_5_b27_b6
            · exact ok_root_3_2_5_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16589)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16586)
            · exact ok_root_3_2_5_b27_b8
            · exact ok_root_3_2_5_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16588)
            · exact ok_root_3_2_5_b27_b10
            · exact ok_root_3_2_5_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16620)
            · exact ok_root_3_2_5_b27_b12
            · exact ok_root_3_2_5_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16622)
            · exact ok_root_3_2_5_b27_b14
            · exact ok_root_3_2_5_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16694)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16659)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16656)
            · exact ok_root_3_2_5_b27_b16
            · exact ok_root_3_2_5_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16658)
            · exact ok_root_3_2_5_b27_b18
            · exact ok_root_3_2_5_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16691)
            · exact ok_root_3_2_5_b27_b20
            · exact ok_root_3_2_5_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16693)
            · exact ok_root_3_2_5_b27_b22
            · exact ok_root_3_2_5_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16727)
            · exact ok_root_3_2_5_b27_b24
            · exact ok_root_3_2_5_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16778)
            · exact ok_root_3_2_5_b27_b26
            · exact ok_root_3_2_5_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16812)
            · exact ok_root_3_2_5_b27_b28
            · exact ok_root_3_2_5_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16871)
            · exact ok_root_3_2_5_b27_b30
            · exact ok_root_3_2_5_b27_b31

private theorem ok_root_3_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.r T4_2.l T5_5.l suffix16872 = some suffix17059 := by decide +kernel

private theorem ok_root_3_2_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.r T4_2.l T5_5.r suffix17059 = some suffix17181 := by decide +kernel

private theorem ok_root_3_2_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.r T4_2.r T5_5.l suffix17181 = some suffix17261 := by decide +kernel

private theorem ok_root_3_2_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.r T4_2.r T5_5.r suffix17261 = some suffix17309 := by decide +kernel

private theorem ok_root_3_2_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_3.v).add T4_2.v).add T5_5.v) T1_0 T2_9 T3_3 T4_2 T5_5 suffix12988 = some suffix17309 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_3 T4_2 T5_5 suffix12989 = some suffix17309
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13671)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13115)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13106)
            · exact ok_root_3_2_5_b0
            · exact ok_root_3_2_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13113)
            · exact ok_root_3_2_5_b2
            · exact ok_root_3_2_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13115)
            · exact ok_root_3_2_5_b4
            · exact ok_root_3_2_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13115)
            · exact ok_root_3_2_5_b6
            · exact ok_root_3_2_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13658)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13507)
            · exact ok_root_3_2_5_b8
            · exact ok_root_3_2_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13657)
            · exact ok_root_3_2_5_b10
            · exact ok_root_3_2_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13663)
            · exact ok_root_3_2_5_b12
            · exact ok_root_3_2_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13670)
            · exact ok_root_3_2_5_b14
            · exact ok_root_3_2_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14310)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14125)
            · exact ok_root_3_2_5_b16
            · exact ok_root_3_2_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14288)
            · exact ok_root_3_2_5_b18
            · exact ok_root_3_2_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14303)
            · exact ok_root_3_2_5_b20
            · exact ok_root_3_2_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14309)
            · exact ok_root_3_2_5_b22
            · exact ok_root_3_2_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15350)
            · exact ok_root_3_2_5_b24
            · exact ok_root_3_2_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16546)
            · exact ok_root_3_2_5_b26
            · exact ok_root_3_2_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17059)
            · exact ok_root_3_2_5_b28
            · exact ok_root_3_2_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17261)
            · exact ok_root_3_2_5_b30
            · exact ok_root_3_2_5_b31

private theorem ok_root_3_2_6 : run_root_3_2 T5_6 suffix17309 = some suffix17330 := by decide +kernel

private theorem ok_root_3_2_7 : run_root_3_2 T5_7 suffix17330 = some suffix17331 := by decide +kernel

private theorem ok_root_3_2_8 : run_root_3_2 T5_8 suffix17331 = some suffix17331 := by decide +kernel

private theorem ok_root_3_2_9 : run_root_3_2 T5_9 suffix17331 = some suffix17331 := by decide +kernel

private theorem ok_root_3_2_10 : run_root_3_2 T5_10 suffix17331 = some suffix17331 := by decide +kernel

private theorem ok_root_3_2_11 : run_root_3_2 T5_11 suffix17331 = some suffix17331 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix12556 = some suffix17331 := by
  have h12 : allH [] run_root_3_2 suffix17331 = some suffix17331 := rfl
  have h11 := prepend (f := run_root_3_2) ok_root_3_2_11 h12
  have h10 := prepend (f := run_root_3_2) ok_root_3_2_10 h11
  have h9 := prepend (f := run_root_3_2) ok_root_3_2_9 h10
  have h8 := prepend (f := run_root_3_2) ok_root_3_2_8 h9
  have h7 := prepend (f := run_root_3_2) ok_root_3_2_7 h8
  have h6 := prepend (f := run_root_3_2) ok_root_3_2_6 h7
  have h5 := prepend (f := run_root_3_2) ok_root_3_2_5 h6
  have h4 := prepend (f := run_root_3_2) ok_root_3_2_4 h5
  have h3 := prepend (f := run_root_3_2) ok_root_3_2_3 h4
  have h2 := prepend (f := run_root_3_2) ok_root_3_2_2 h3
  have h1 := prepend (f := run_root_3_2) ok_root_3_2_1 h2
  have h0 := prepend (f := run_root_3_2) ok_root_3_2_0 h1
  exact h0

private theorem ok_root_3_3 : run_root_3 T4_3 suffix17331 = some suffix17342 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix17342 = some suffix17344 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix17344 = some suffix17346 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix17346 = some suffix17348 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix17348 = some suffix17356 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix17356 = some suffix17370 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix17370 = some suffix17375 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix17375 = some suffix17375 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix17375 = some suffix17375 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix12009 = some suffix17375 := by
  have h12 : allH [] run_root_3 suffix17375 = some suffix17375 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

private theorem ok_root_4 : run_root T3_4 suffix17375 = some suffix17426 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix17426 = some suffix17442 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix17442 = some suffix17461 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix17461 = some suffix17518 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix17518 = some suffix17531 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix17531 = some suffix17534 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix17534 = some suffix17537 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix17537 = some suffix17543 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_0.v).add T2_9.v) T1_0 T2_9 L3 L4 L5 suffix0 = some suffix17543 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_9 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_0_9 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_9 L3 L4 L5 hs_0_9 = true := by
  rw [Replay00_09.original]
  exact Replay00_09.checked
#print axioms sub2_0_9
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_0_9 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
