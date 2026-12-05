import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell05_01
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_1.v).add v.v) T1_5 T2_1 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix23 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix23 = some suffix62 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_1.v).add T3_2.v).add v.v) T1_5 T2_1 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix62 = some suffix62 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix62 = some suffix62 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix62 = some suffix63 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix63 = some suffix66 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix66 = some suffix66 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix66 = some suffix67 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix67 = some suffix69 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix69 = some suffix71 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix71 = some suffix79 := by decide +kernel

private noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_2.v).add T4_9.v).add v.v) T1_5 T2_1 T3_2 T4_9 v

private theorem ok_root_2_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.l T3_2.l T4_9.l T5_0.l suffix80 = some suffix81 := by decide +kernel

private theorem ok_root_2_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.l T3_2.l T4_9.l T5_0.r suffix81 = some suffix81 := by decide +kernel

private theorem ok_root_2_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.l T3_2.l T4_9.r T5_0.l suffix81 = some suffix82 := by decide +kernel

private theorem ok_root_2_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.l T3_2.l T4_9.r T5_0.r suffix82 = some suffix83 := by decide +kernel

private theorem ok_root_2_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.l T3_2.r T4_9.l T5_0.l suffix83 = some suffix86 := by decide +kernel

private theorem ok_root_2_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.l T3_2.r T4_9.l T5_0.r suffix86 = some suffix86 := by decide +kernel

private theorem ok_root_2_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.l T3_2.r T4_9.r T5_0.l suffix86 = some suffix87 := by decide +kernel

private theorem ok_root_2_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.l T3_2.r T4_9.r T5_0.r suffix87 = some suffix88 := by decide +kernel

private theorem ok_root_2_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.r T3_2.l T4_9.l T5_0.l suffix88 = some suffix175 := by decide +kernel

private theorem ok_root_2_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.r T3_2.l T4_9.l T5_0.r suffix175 = some suffix209 := by decide +kernel

private theorem ok_root_2_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.r T3_2.l T4_9.r T5_0.l suffix209 = some suffix304 := by decide +kernel

private theorem ok_root_2_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.r T3_2.l T4_9.r T5_0.r suffix304 = some suffix375 := by decide +kernel

private theorem ok_root_2_9_0_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.l suffix376 = some suffix377 := by decide +kernel

private theorem ok_root_2_9_0_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.r suffix377 = some suffix378 := by decide +kernel

private theorem ok_root_2_9_0_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.l suffix378 = some suffix395 := by decide +kernel

private theorem ok_root_2_9_0_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.r suffix395 = some suffix420 := by decide +kernel

private theorem ok_root_2_9_0_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.l suffix420 = some suffix421 := by decide +kernel

private theorem ok_root_2_9_0_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.r suffix421 = some suffix422 := by decide +kernel

private theorem ok_root_2_9_0_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.l suffix422 = some suffix428 := by decide +kernel

private theorem ok_root_2_9_0_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.r suffix428 = some suffix442 := by decide +kernel

private theorem ok_root_2_9_0_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.l suffix442 = some suffix457 := by decide +kernel

private theorem ok_root_2_9_0_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.r suffix457 = some suffix482 := by decide +kernel

private theorem ok_root_2_9_0_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.l suffix482 = some suffix515 := by decide +kernel

private theorem ok_root_2_9_0_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.r suffix515 = some suffix548 := by decide +kernel

private theorem ok_root_2_9_0_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.l suffix548 = some suffix549 := by decide +kernel

private theorem ok_root_2_9_0_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.r suffix549 = some suffix565 := by decide +kernel

private theorem ok_root_2_9_0_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.l suffix565 = some suffix592 := by decide +kernel

private theorem ok_root_2_9_0_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.r suffix592 = some suffix625 := by decide +kernel

private theorem ok_root_2_9_0_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.l suffix625 = some suffix625 := by decide +kernel

private theorem ok_root_2_9_0_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.r suffix625 = some suffix625 := by decide +kernel

private theorem ok_root_2_9_0_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.l suffix625 = some suffix626 := by decide +kernel

private theorem ok_root_2_9_0_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.r suffix626 = some suffix627 := by decide +kernel

private theorem ok_root_2_9_0_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.l suffix627 = some suffix627 := by decide +kernel

private theorem ok_root_2_9_0_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.r suffix627 = some suffix627 := by decide +kernel

private theorem ok_root_2_9_0_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.l suffix627 = some suffix628 := by decide +kernel

private theorem ok_root_2_9_0_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.r suffix628 = some suffix629 := by decide +kernel

private theorem ok_root_2_9_0_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.l suffix629 = some suffix630 := by decide +kernel

private theorem ok_root_2_9_0_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.r suffix630 = some suffix631 := by decide +kernel

private theorem ok_root_2_9_0_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.l suffix631 = some suffix632 := by decide +kernel

private theorem ok_root_2_9_0_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.r suffix632 = some suffix659 := by decide +kernel

private theorem ok_root_2_9_0_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.l suffix659 = some suffix660 := by decide +kernel

private theorem ok_root_2_9_0_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.r suffix660 = some suffix661 := by decide +kernel

private theorem ok_root_2_9_0_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.l suffix661 = some suffix662 := by decide +kernel

private theorem ok_root_2_9_0_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.r suffix662 = some suffix682 := by decide +kernel

private theorem ok_root_2_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.r T3_2.r T4_9.l T5_0.l suffix375 = some suffix682 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_2.r T4_9.l T5_0.l suffix376 = some suffix682
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix442)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix420)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix377)
            · exact ok_root_2_9_0_b12_b0
            · exact ok_root_2_9_0_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
            · exact ok_root_2_9_0_b12_b2
            · exact ok_root_2_9_0_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
            · exact ok_root_2_9_0_b12_b4
            · exact ok_root_2_9_0_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix428)
            · exact ok_root_2_9_0_b12_b6
            · exact ok_root_2_9_0_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix457)
            · exact ok_root_2_9_0_b12_b8
            · exact ok_root_2_9_0_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix515)
            · exact ok_root_2_9_0_b12_b10
            · exact ok_root_2_9_0_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix549)
            · exact ok_root_2_9_0_b12_b12
            · exact ok_root_2_9_0_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
            · exact ok_root_2_9_0_b12_b14
            · exact ok_root_2_9_0_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
            · exact ok_root_2_9_0_b12_b16
            · exact ok_root_2_9_0_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
            · exact ok_root_2_9_0_b12_b18
            · exact ok_root_2_9_0_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_2_9_0_b12_b20
            · exact ok_root_2_9_0_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
            · exact ok_root_2_9_0_b12_b22
            · exact ok_root_2_9_0_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
            · exact ok_root_2_9_0_b12_b24
            · exact ok_root_2_9_0_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
            · exact ok_root_2_9_0_b12_b26
            · exact ok_root_2_9_0_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
            · exact ok_root_2_9_0_b12_b28
            · exact ok_root_2_9_0_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
            · exact ok_root_2_9_0_b12_b30
            · exact ok_root_2_9_0_b12_b31

private theorem ok_root_2_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.r T3_2.r T4_9.l T5_0.r suffix682 = some suffix808 := by decide +kernel

private theorem ok_root_2_9_0_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.l T5_0.l.l suffix809 = some suffix810 := by decide +kernel

private theorem ok_root_2_9_0_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.l T5_0.l.r suffix810 = some suffix811 := by decide +kernel

private theorem ok_root_2_9_0_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.r T5_0.l.l suffix811 = some suffix812 := by decide +kernel

private theorem ok_root_2_9_0_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.r T5_0.l.r suffix812 = some suffix813 := by decide +kernel

private theorem ok_root_2_9_0_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.l T5_0.l.l suffix813 = some suffix814 := by decide +kernel

private theorem ok_root_2_9_0_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.l T5_0.l.r suffix814 = some suffix815 := by decide +kernel

private theorem ok_root_2_9_0_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.r T5_0.l.l suffix815 = some suffix816 := by decide +kernel

private theorem ok_root_2_9_0_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.r T5_0.l.r suffix816 = some suffix817 := by decide +kernel

private theorem ok_root_2_9_0_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.l T5_0.l.l suffix817 = some suffix850 := by decide +kernel

private theorem ok_root_2_9_0_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.l T5_0.l.r suffix850 = some suffix883 := by decide +kernel

private theorem ok_root_2_9_0_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.r T5_0.l.l suffix883 = some suffix884 := by decide +kernel

private theorem ok_root_2_9_0_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.r T5_0.l.r suffix884 = some suffix917 := by decide +kernel

private theorem ok_root_2_9_0_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.l T5_0.l.l suffix917 = some suffix948 := by decide +kernel

private theorem ok_root_2_9_0_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.l T5_0.l.r suffix948 = some suffix981 := by decide +kernel

private theorem ok_root_2_9_0_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.r T5_0.l.l suffix981 = some suffix982 := by decide +kernel

private theorem ok_root_2_9_0_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.r T5_0.l.r suffix982 = some suffix1013 := by decide +kernel

private theorem ok_root_2_9_0_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.l T5_0.l.l suffix1013 = some suffix1014 := by decide +kernel

private theorem ok_root_2_9_0_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.l T5_0.l.r suffix1014 = some suffix1015 := by decide +kernel

private theorem ok_root_2_9_0_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.r T5_0.l.l suffix1015 = some suffix1016 := by decide +kernel

private theorem ok_root_2_9_0_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.r T5_0.l.r suffix1016 = some suffix1017 := by decide +kernel

private theorem ok_root_2_9_0_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.r.l T5_0.l.l suffix1017 = some suffix1018 := by decide +kernel

private theorem ok_root_2_9_0_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.r.l T5_0.l.r suffix1018 = some suffix1019 := by decide +kernel

private theorem ok_root_2_9_0_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.r.r T5_0.l.l suffix1019 = some suffix1020 := by decide +kernel

private theorem ok_root_2_9_0_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.r.r T5_0.l.r suffix1020 = some suffix1021 := by decide +kernel

private theorem ok_root_2_9_0_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.r.l T5_0.l.l suffix1021 = some suffix1054 := by decide +kernel

private theorem ok_root_2_9_0_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.r.l T5_0.l.r suffix1054 = some suffix1087 := by decide +kernel

private theorem ok_root_2_9_0_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.r.r T5_0.l.l suffix1087 = some suffix1088 := by decide +kernel

private theorem ok_root_2_9_0_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.r.r T5_0.l.r suffix1088 = some suffix1121 := by decide +kernel

private theorem ok_root_2_9_0_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.r.l T5_0.l.l suffix1121 = some suffix1150 := by decide +kernel

private theorem ok_root_2_9_0_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.r.l T5_0.l.r suffix1150 = some suffix1183 := by decide +kernel

private theorem ok_root_2_9_0_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.r.r T5_0.l.l suffix1183 = some suffix1184 := by decide +kernel

private theorem ok_root_2_9_0_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.r.r T5_0.l.r suffix1184 = some suffix1217 := by decide +kernel

private theorem ok_root_2_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.r T3_2.r T4_9.r T5_0.l suffix808 = some suffix1217 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_2.r T4_9.r T5_0.l suffix809 = some suffix1217
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix817)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_2_9_0_b14_b0
            · exact ok_root_2_9_0_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_2_9_0_b14_b2
            · exact ok_root_2_9_0_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
            · exact ok_root_2_9_0_b14_b4
            · exact ok_root_2_9_0_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
            · exact ok_root_2_9_0_b14_b6
            · exact ok_root_2_9_0_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix850)
            · exact ok_root_2_9_0_b14_b8
            · exact ok_root_2_9_0_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix884)
            · exact ok_root_2_9_0_b14_b10
            · exact ok_root_2_9_0_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix948)
            · exact ok_root_2_9_0_b14_b12
            · exact ok_root_2_9_0_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
            · exact ok_root_2_9_0_b14_b14
            · exact ok_root_2_9_0_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1014)
            · exact ok_root_2_9_0_b14_b16
            · exact ok_root_2_9_0_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
            · exact ok_root_2_9_0_b14_b18
            · exact ok_root_2_9_0_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
            · exact ok_root_2_9_0_b14_b20
            · exact ok_root_2_9_0_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
            · exact ok_root_2_9_0_b14_b22
            · exact ok_root_2_9_0_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1121)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1054)
            · exact ok_root_2_9_0_b14_b24
            · exact ok_root_2_9_0_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1088)
            · exact ok_root_2_9_0_b14_b26
            · exact ok_root_2_9_0_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
            · exact ok_root_2_9_0_b14_b28
            · exact ok_root_2_9_0_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1184)
            · exact ok_root_2_9_0_b14_b30
            · exact ok_root_2_9_0_b14_b31

private theorem ok_root_2_9_0_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.l T5_0.r.l suffix1218 = some suffix1219 := by decide +kernel

private theorem ok_root_2_9_0_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.l T5_0.r.r suffix1219 = some suffix1220 := by decide +kernel

private theorem ok_root_2_9_0_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.r T5_0.r.l suffix1220 = some suffix1221 := by decide +kernel

private theorem ok_root_2_9_0_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.r T5_0.r.r suffix1221 = some suffix1221 := by decide +kernel

private theorem ok_root_2_9_0_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.l T5_0.r.l suffix1221 = some suffix1222 := by decide +kernel

private theorem ok_root_2_9_0_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.l T5_0.r.r suffix1222 = some suffix1223 := by decide +kernel

private theorem ok_root_2_9_0_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.r T5_0.r.l suffix1223 = some suffix1224 := by decide +kernel

private theorem ok_root_2_9_0_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.r T5_0.r.r suffix1224 = some suffix1224 := by decide +kernel

private theorem ok_root_2_9_0_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.l T5_0.r.l suffix1224 = some suffix1257 := by decide +kernel

private theorem ok_root_2_9_0_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.l T5_0.r.r suffix1257 = some suffix1258 := by decide +kernel

private theorem ok_root_2_9_0_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.r T5_0.r.l suffix1258 = some suffix1289 := by decide +kernel

private theorem ok_root_2_9_0_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.r T5_0.r.r suffix1289 = some suffix1290 := by decide +kernel

private theorem ok_root_2_9_0_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.l T5_0.r.l suffix1290 = some suffix1323 := by decide +kernel

private theorem ok_root_2_9_0_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.l T5_0.r.r suffix1323 = some suffix1324 := by decide +kernel

private theorem ok_root_2_9_0_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.r T5_0.r.l suffix1324 = some suffix1357 := by decide +kernel

private theorem ok_root_2_9_0_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.r T5_0.r.r suffix1357 = some suffix1358 := by decide +kernel

private theorem ok_root_2_9_0_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.l T5_0.r.l suffix1358 = some suffix1359 := by decide +kernel

private theorem ok_root_2_9_0_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.l T5_0.r.r suffix1359 = some suffix1359 := by decide +kernel

private theorem ok_root_2_9_0_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.r T5_0.r.l suffix1359 = some suffix1360 := by decide +kernel

private theorem ok_root_2_9_0_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.r T5_0.r.r suffix1360 = some suffix1360 := by decide +kernel

private theorem ok_root_2_9_0_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.r.l T5_0.r.l suffix1360 = some suffix1361 := by decide +kernel

private theorem ok_root_2_9_0_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.r.l T5_0.r.r suffix1361 = some suffix1361 := by decide +kernel

private theorem ok_root_2_9_0_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.r.r T5_0.r.l suffix1361 = some suffix1362 := by decide +kernel

private theorem ok_root_2_9_0_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.r.r T5_0.r.r suffix1362 = some suffix1362 := by decide +kernel

private theorem ok_root_2_9_0_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.r.l T5_0.r.l suffix1362 = some suffix1393 := by decide +kernel

private theorem ok_root_2_9_0_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.r.l T5_0.r.r suffix1393 = some suffix1394 := by decide +kernel

private theorem ok_root_2_9_0_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.r.r T5_0.r.l suffix1394 = some suffix1419 := by decide +kernel

private theorem ok_root_2_9_0_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.r.r T5_0.r.r suffix1419 = some suffix1420 := by decide +kernel

private theorem ok_root_2_9_0_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.r.l T5_0.r.l suffix1420 = some suffix1453 := by decide +kernel

private theorem ok_root_2_9_0_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.r.l T5_0.r.r suffix1453 = some suffix1454 := by decide +kernel

private theorem ok_root_2_9_0_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.r.r T5_0.r.l suffix1454 = some suffix1487 := by decide +kernel

private theorem ok_root_2_9_0_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.r.r T5_0.r.r suffix1487 = some suffix1488 := by decide +kernel

private theorem ok_root_2_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.r T3_2.r T4_9.r T5_0.r suffix1217 = some suffix1488 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_2.r T4_9.r T5_0.r suffix1218 = some suffix1488
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1358)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
            · exact ok_root_2_9_0_b15_b0
            · exact ok_root_2_9_0_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
            · exact ok_root_2_9_0_b15_b2
            · exact ok_root_2_9_0_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_2_9_0_b15_b4
            · exact ok_root_2_9_0_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
            · exact ok_root_2_9_0_b15_b6
            · exact ok_root_2_9_0_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1290)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1257)
            · exact ok_root_2_9_0_b15_b8
            · exact ok_root_2_9_0_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1289)
            · exact ok_root_2_9_0_b15_b10
            · exact ok_root_2_9_0_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1323)
            · exact ok_root_2_9_0_b15_b12
            · exact ok_root_2_9_0_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
            · exact ok_root_2_9_0_b15_b14
            · exact ok_root_2_9_0_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1362)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
            · exact ok_root_2_9_0_b15_b16
            · exact ok_root_2_9_0_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
            · exact ok_root_2_9_0_b15_b18
            · exact ok_root_2_9_0_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1361)
            · exact ok_root_2_9_0_b15_b20
            · exact ok_root_2_9_0_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1362)
            · exact ok_root_2_9_0_b15_b22
            · exact ok_root_2_9_0_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1420)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_2_9_0_b15_b24
            · exact ok_root_2_9_0_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1419)
            · exact ok_root_2_9_0_b15_b26
            · exact ok_root_2_9_0_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
            · exact ok_root_2_9_0_b15_b28
            · exact ok_root_2_9_0_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
            · exact ok_root_2_9_0_b15_b30
            · exact ok_root_2_9_0_b15_b31

private theorem ok_root_2_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.l T3_2.l T4_9.l T5_0.l suffix1488 = some suffix1488 := by decide +kernel

private theorem ok_root_2_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.l T3_2.l T4_9.l T5_0.r suffix1488 = some suffix1488 := by decide +kernel

private theorem ok_root_2_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.l T3_2.l T4_9.r T5_0.l suffix1488 = some suffix1488 := by decide +kernel

private theorem ok_root_2_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.l T3_2.l T4_9.r T5_0.r suffix1488 = some suffix1488 := by decide +kernel

private theorem ok_root_2_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.l T3_2.r T4_9.l T5_0.l suffix1488 = some suffix1488 := by decide +kernel

private theorem ok_root_2_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.l T3_2.r T4_9.l T5_0.r suffix1488 = some suffix1488 := by decide +kernel

private theorem ok_root_2_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.l T3_2.r T4_9.r T5_0.l suffix1488 = some suffix1489 := by decide +kernel

private theorem ok_root_2_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.l T3_2.r T4_9.r T5_0.r suffix1489 = some suffix1489 := by decide +kernel

private theorem ok_root_2_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.r T3_2.l T4_9.l T5_0.l suffix1489 = some suffix1490 := by decide +kernel

private theorem ok_root_2_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.r T3_2.l T4_9.l T5_0.r suffix1490 = some suffix1490 := by decide +kernel

private theorem ok_root_2_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.r T3_2.l T4_9.r T5_0.l suffix1490 = some suffix1491 := by decide +kernel

private theorem ok_root_2_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.r T3_2.l T4_9.r T5_0.r suffix1491 = some suffix1492 := by decide +kernel

private theorem ok_root_2_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.r T3_2.r T4_9.l T5_0.l suffix1492 = some suffix1497 := by decide +kernel

private theorem ok_root_2_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.r T3_2.r T4_9.l T5_0.r suffix1497 = some suffix1498 := by decide +kernel

private theorem ok_root_2_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.r T3_2.r T4_9.r T5_0.l suffix1498 = some suffix1519 := by decide +kernel

private theorem ok_root_2_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.r T3_2.r T4_9.r T5_0.r suffix1519 = some suffix1531 := by decide +kernel

private theorem ok_root_2_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_2.v).add T4_9.v).add T5_0.v) T1_5 T2_1 T3_2 T4_9 T5_0 suffix79 = some suffix1531 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_1 T3_2 T4_9 T5_0 suffix80 = some suffix1531
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix88)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix83)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix81)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix81)
            · exact ok_root_2_9_0_b0
            · exact ok_root_2_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix82)
            · exact ok_root_2_9_0_b2
            · exact ok_root_2_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix86)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix86)
            · exact ok_root_2_9_0_b4
            · exact ok_root_2_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix87)
            · exact ok_root_2_9_0_b6
            · exact ok_root_2_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix175)
            · exact ok_root_2_9_0_b8
            · exact ok_root_2_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix304)
            · exact ok_root_2_9_0_b10
            · exact ok_root_2_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix682)
            · exact ok_root_2_9_0_b12
            · exact ok_root_2_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1217)
            · exact ok_root_2_9_0_b14
            · exact ok_root_2_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
            · exact ok_root_2_9_0_b16
            · exact ok_root_2_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
            · exact ok_root_2_9_0_b18
            · exact ok_root_2_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
            · exact ok_root_2_9_0_b20
            · exact ok_root_2_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
            · exact ok_root_2_9_0_b22
            · exact ok_root_2_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1492)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1490)
            · exact ok_root_2_9_0_b24
            · exact ok_root_2_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1491)
            · exact ok_root_2_9_0_b26
            · exact ok_root_2_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1497)
            · exact ok_root_2_9_0_b28
            · exact ok_root_2_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1519)
            · exact ok_root_2_9_0_b30
            · exact ok_root_2_9_0_b31

private theorem ok_root_2_9_1 : run_root_2_9 T5_1 suffix1531 = some suffix1536 := by decide +kernel

private theorem ok_root_2_9_2 : run_root_2_9 T5_2 suffix1536 = some suffix1536 := by decide +kernel

private theorem ok_root_2_9_3 : run_root_2_9 T5_3 suffix1536 = some suffix1536 := by decide +kernel

private theorem ok_root_2_9_4 : run_root_2_9 T5_4 suffix1536 = some suffix1536 := by decide +kernel

private theorem ok_root_2_9_5 : run_root_2_9 T5_5 suffix1536 = some suffix1536 := by decide +kernel

private theorem ok_root_2_9_6 : run_root_2_9 T5_6 suffix1536 = some suffix1536 := by decide +kernel

private theorem ok_root_2_9_7 : run_root_2_9 T5_7 suffix1536 = some suffix1536 := by decide +kernel

private theorem ok_root_2_9_8 : run_root_2_9 T5_8 suffix1536 = some suffix1537 := by decide +kernel

private theorem ok_root_2_9_9 : run_root_2_9 T5_9 suffix1537 = some suffix1538 := by decide +kernel

private theorem ok_root_2_9_10 : run_root_2_9 T5_10 suffix1538 = some suffix1539 := by decide +kernel

private theorem ok_root_2_9_11 : run_root_2_9 T5_11 suffix1539 = some suffix1604 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix79 = some suffix1604 := by
  have h12 : allH [] run_root_2_9 suffix1604 = some suffix1604 := rfl
  have h11 := prepend (f := run_root_2_9) ok_root_2_9_11 h12
  have h10 := prepend (f := run_root_2_9) ok_root_2_9_10 h11
  have h9 := prepend (f := run_root_2_9) ok_root_2_9_9 h10
  have h8 := prepend (f := run_root_2_9) ok_root_2_9_8 h9
  have h7 := prepend (f := run_root_2_9) ok_root_2_9_7 h8
  have h6 := prepend (f := run_root_2_9) ok_root_2_9_6 h7
  have h5 := prepend (f := run_root_2_9) ok_root_2_9_5 h6
  have h4 := prepend (f := run_root_2_9) ok_root_2_9_4 h5
  have h3 := prepend (f := run_root_2_9) ok_root_2_9_3 h4
  have h2 := prepend (f := run_root_2_9) ok_root_2_9_2 h3
  have h1 := prepend (f := run_root_2_9) ok_root_2_9_1 h2
  have h0 := prepend (f := run_root_2_9) ok_root_2_9_0 h1
  exact h0

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1604 = some suffix1644 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1644 = some suffix1644 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix62 = some suffix1644 := by
  have h12 : allH [] run_root_2 suffix1644 = some suffix1644 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_1.v).add T3_3.v).add v.v) T1_5 T2_1 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1644 = some suffix1644 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1644 = some suffix1644 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1644 = some suffix1651 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix1651 = some suffix1762 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix1762 = some suffix1771 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix1771 = some suffix1771 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix1771 = some suffix1772 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix1772 = some suffix1773 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix1773 = some suffix1775 := by decide +kernel

private noncomputable def run_root_3_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_3.v).add T4_9.v).add v.v) T1_5 T2_1 T3_3 T4_9 v

private theorem ok_root_3_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.l T3_3.l T4_9.l T5_0.l suffix1776 = some suffix1776 := by decide +kernel

private theorem ok_root_3_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.l T3_3.l T4_9.l T5_0.r suffix1776 = some suffix1776 := by decide +kernel

private theorem ok_root_3_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.l T3_3.l T4_9.r T5_0.l suffix1776 = some suffix1777 := by decide +kernel

private theorem ok_root_3_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.l T3_3.l T4_9.r T5_0.r suffix1777 = some suffix1777 := by decide +kernel

private theorem ok_root_3_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.l T3_3.r T4_9.l T5_0.l suffix1777 = some suffix1777 := by decide +kernel

private theorem ok_root_3_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.l T3_3.r T4_9.l T5_0.r suffix1777 = some suffix1777 := by decide +kernel

private theorem ok_root_3_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.l T3_3.r T4_9.r T5_0.l suffix1777 = some suffix1777 := by decide +kernel

private theorem ok_root_3_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.l T3_3.r T4_9.r T5_0.r suffix1777 = some suffix1777 := by decide +kernel

private theorem ok_root_3_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.r T3_3.l T4_9.l T5_0.l suffix1777 = some suffix1829 := by decide +kernel

private theorem ok_root_3_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.r T3_3.l T4_9.l T5_0.r suffix1829 = some suffix1879 := by decide +kernel

private theorem ok_root_3_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.r T3_3.l T4_9.r T5_0.l suffix1879 = some suffix2030 := by decide +kernel

private theorem ok_root_3_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.r T3_3.l T4_9.r T5_0.r suffix2030 = some suffix2196 := by decide +kernel

private theorem ok_root_3_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.r T3_3.r T4_9.l T5_0.l suffix2196 = some suffix2196 := by decide +kernel

private theorem ok_root_3_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.r T3_3.r T4_9.l T5_0.r suffix2196 = some suffix2197 := by decide +kernel

private theorem ok_root_3_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.r T3_3.r T4_9.r T5_0.l suffix2197 = some suffix2198 := by decide +kernel

private theorem ok_root_3_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.r T3_3.r T4_9.r T5_0.r suffix2198 = some suffix2202 := by decide +kernel

private theorem ok_root_3_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.l T3_3.l T4_9.l T5_0.l suffix2202 = some suffix2202 := by decide +kernel

private theorem ok_root_3_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.l T3_3.l T4_9.l T5_0.r suffix2202 = some suffix2202 := by decide +kernel

private theorem ok_root_3_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.l T3_3.l T4_9.r T5_0.l suffix2202 = some suffix2202 := by decide +kernel

private theorem ok_root_3_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.l T3_3.l T4_9.r T5_0.r suffix2202 = some suffix2202 := by decide +kernel

private theorem ok_root_3_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.l T3_3.r T4_9.l T5_0.l suffix2202 = some suffix2202 := by decide +kernel

private theorem ok_root_3_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.l T3_3.r T4_9.l T5_0.r suffix2202 = some suffix2202 := by decide +kernel

private theorem ok_root_3_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.l T3_3.r T4_9.r T5_0.l suffix2202 = some suffix2202 := by decide +kernel

private theorem ok_root_3_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.l T3_3.r T4_9.r T5_0.r suffix2202 = some suffix2202 := by decide +kernel

private theorem ok_root_3_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.r T3_3.l T4_9.l T5_0.l suffix2202 = some suffix2204 := by decide +kernel

private theorem ok_root_3_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.r T3_3.l T4_9.l T5_0.r suffix2204 = some suffix2206 := by decide +kernel

private theorem ok_root_3_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.r T3_3.l T4_9.r T5_0.l suffix2206 = some suffix2220 := by decide +kernel

private theorem ok_root_3_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.r T3_3.l T4_9.r T5_0.r suffix2220 = some suffix2235 := by decide +kernel

private theorem ok_root_3_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.r T2_1.r T3_3.r T4_9.l T5_0.l suffix2235 = some suffix2235 := by decide +kernel

private theorem ok_root_3_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.r T2_1.r T3_3.r T4_9.l T5_0.r suffix2235 = some suffix2235 := by decide +kernel

private theorem ok_root_3_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.r T2_1.r T3_3.r T4_9.r T5_0.l suffix2235 = some suffix2236 := by decide +kernel

private theorem ok_root_3_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.r T2_1.r T3_3.r T4_9.r T5_0.r suffix2236 = some suffix2239 := by decide +kernel

private theorem ok_root_3_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_3.v).add T4_9.v).add T5_0.v) T1_5 T2_1 T3_3 T4_9 T5_0 suffix1775 = some suffix2239 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_1 T3_3 T4_9 T5_0 suffix1776 = some suffix2239
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
            · exact ok_root_3_9_0_b0
            · exact ok_root_3_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
            · exact ok_root_3_9_0_b2
            · exact ok_root_3_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
            · exact ok_root_3_9_0_b4
            · exact ok_root_3_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
            · exact ok_root_3_9_0_b6
            · exact ok_root_3_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2196)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
            · exact ok_root_3_9_0_b8
            · exact ok_root_3_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_3_9_0_b10
            · exact ok_root_3_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2196)
            · exact ok_root_3_9_0_b12
            · exact ok_root_3_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
            · exact ok_root_3_9_0_b14
            · exact ok_root_3_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
            · exact ok_root_3_9_0_b16
            · exact ok_root_3_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
            · exact ok_root_3_9_0_b18
            · exact ok_root_3_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
            · exact ok_root_3_9_0_b20
            · exact ok_root_3_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
            · exact ok_root_3_9_0_b22
            · exact ok_root_3_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2204)
            · exact ok_root_3_9_0_b24
            · exact ok_root_3_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
            · exact ok_root_3_9_0_b26
            · exact ok_root_3_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
            · exact ok_root_3_9_0_b28
            · exact ok_root_3_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2236)
            · exact ok_root_3_9_0_b30
            · exact ok_root_3_9_0_b31

private theorem ok_root_3_9_1 : run_root_3_9 T5_1 suffix2239 = some suffix2244 := by decide +kernel

private theorem ok_root_3_9_2 : run_root_3_9 T5_2 suffix2244 = some suffix2244 := by decide +kernel

private theorem ok_root_3_9_3 : run_root_3_9 T5_3 suffix2244 = some suffix2244 := by decide +kernel

private theorem ok_root_3_9_4 : run_root_3_9 T5_4 suffix2244 = some suffix2244 := by decide +kernel

private theorem ok_root_3_9_5 : run_root_3_9 T5_5 suffix2244 = some suffix2244 := by decide +kernel

private theorem ok_root_3_9_6 : run_root_3_9 T5_6 suffix2244 = some suffix2244 := by decide +kernel

private theorem ok_root_3_9_7 : run_root_3_9 T5_7 suffix2244 = some suffix2244 := by decide +kernel

private theorem ok_root_3_9_8 : run_root_3_9 T5_8 suffix2244 = some suffix2244 := by decide +kernel

private theorem ok_root_3_9_9 : run_root_3_9 T5_9 suffix2244 = some suffix2244 := by decide +kernel

private theorem ok_root_3_9_10 : run_root_3_9 T5_10 suffix2244 = some suffix2244 := by decide +kernel

private theorem ok_root_3_9_11 : run_root_3_9 T5_11 suffix2244 = some suffix2248 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix1775 = some suffix2248 := by
  have h12 : allH [] run_root_3_9 suffix2248 = some suffix2248 := rfl
  have h11 := prepend (f := run_root_3_9) ok_root_3_9_11 h12
  have h10 := prepend (f := run_root_3_9) ok_root_3_9_10 h11
  have h9 := prepend (f := run_root_3_9) ok_root_3_9_9 h10
  have h8 := prepend (f := run_root_3_9) ok_root_3_9_8 h9
  have h7 := prepend (f := run_root_3_9) ok_root_3_9_7 h8
  have h6 := prepend (f := run_root_3_9) ok_root_3_9_6 h7
  have h5 := prepend (f := run_root_3_9) ok_root_3_9_5 h6
  have h4 := prepend (f := run_root_3_9) ok_root_3_9_4 h5
  have h3 := prepend (f := run_root_3_9) ok_root_3_9_3 h4
  have h2 := prepend (f := run_root_3_9) ok_root_3_9_2 h3
  have h1 := prepend (f := run_root_3_9) ok_root_3_9_1 h2
  have h0 := prepend (f := run_root_3_9) ok_root_3_9_0 h1
  exact h0

private theorem ok_root_3_10 : run_root_3 T4_10 suffix2248 = some suffix2286 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix2286 = some suffix2287 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1644 = some suffix2287 := by
  have h12 : allH [] run_root_3 suffix2287 = some suffix2287 := rfl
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

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_1.v).add T3_4.v).add v.v) T1_5 T2_1 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix2287 = some suffix2288 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix2288 = some suffix2290 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix2290 = some suffix2341 := by decide +kernel

private noncomputable def run_root_4_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_4.v).add T4_3.v).add v.v) T1_5 T2_1 T3_4 T4_3 v

private theorem ok_root_4_3_0 : run_root_4_3 T5_0 suffix2341 = some suffix2344 := by decide +kernel

private theorem ok_root_4_3_1 : run_root_4_3 T5_1 suffix2344 = some suffix2344 := by decide +kernel

private theorem ok_root_4_3_2 : run_root_4_3 T5_2 suffix2344 = some suffix2344 := by decide +kernel

private theorem ok_root_4_3_3 : run_root_4_3 T5_3 suffix2344 = some suffix2344 := by decide +kernel

private theorem ok_root_4_3_4 : run_root_4_3 T5_4 suffix2344 = some suffix2344 := by decide +kernel

private theorem ok_root_4_3_5 : run_root_4_3 T5_5 suffix2344 = some suffix2344 := by decide +kernel

private theorem ok_root_4_3_6 : run_root_4_3 T5_6 suffix2344 = some suffix2344 := by decide +kernel

private theorem ok_root_4_3_7 : run_root_4_3 T5_7 suffix2344 = some suffix2344 := by decide +kernel

private theorem ok_root_4_3_8 : run_root_4_3 T5_8 suffix2344 = some suffix2344 := by decide +kernel

private theorem ok_root_4_3_9 : run_root_4_3 T5_9 suffix2344 = some suffix2353 := by decide +kernel

private theorem ok_root_4_3_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_1.l T3_4.l T4_3.l T5_10.l suffix2354 = some suffix2457 := by decide +kernel

private theorem ok_root_4_3_10_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.l suffix2458 = some suffix2459 := by decide +kernel

private theorem ok_root_4_3_10_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.r suffix2459 = some suffix2460 := by decide +kernel

private theorem ok_root_4_3_10_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.l suffix2460 = some suffix2473 := by decide +kernel

private theorem ok_root_4_3_10_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.r suffix2473 = some suffix2483 := by decide +kernel

private theorem ok_root_4_3_10_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.l suffix2483 = some suffix2498 := by decide +kernel

private theorem ok_root_4_3_10_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.r suffix2498 = some suffix2505 := by decide +kernel

private theorem ok_root_4_3_10_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.l suffix2505 = some suffix2526 := by decide +kernel

private theorem ok_root_4_3_10_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.r suffix2526 = some suffix2550 := by decide +kernel

private theorem ok_root_4_3_10_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.r.l suffix2550 = some suffix2551 := by decide +kernel

private theorem ok_root_4_3_10_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.r.r suffix2551 = some suffix2552 := by decide +kernel

private theorem ok_root_4_3_10_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.r.l suffix2552 = some suffix2585 := by decide +kernel

private theorem ok_root_4_3_10_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.r.r suffix2585 = some suffix2617 := by decide +kernel

private theorem ok_root_4_3_10_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.r.l suffix2617 = some suffix2650 := by decide +kernel

private theorem ok_root_4_3_10_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.r.r suffix2650 = some suffix2677 := by decide +kernel

private theorem ok_root_4_3_10_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.r.l suffix2677 = some suffix2710 := by decide +kernel

private theorem ok_root_4_3_10_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.r.r suffix2710 = some suffix2743 := by decide +kernel

private theorem ok_root_4_3_10_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.l suffix2743 = some suffix2744 := by decide +kernel

private theorem ok_root_4_3_10_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.r suffix2744 = some suffix2744 := by decide +kernel

private theorem ok_root_4_3_10_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.l suffix2744 = some suffix2745 := by decide +kernel

private theorem ok_root_4_3_10_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.r suffix2745 = some suffix2746 := by decide +kernel

private theorem ok_root_4_3_10_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.l suffix2746 = some suffix2747 := by decide +kernel

private theorem ok_root_4_3_10_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.r suffix2747 = some suffix2748 := by decide +kernel

private theorem ok_root_4_3_10_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.l suffix2748 = some suffix2749 := by decide +kernel

private theorem ok_root_4_3_10_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.r suffix2749 = some suffix2750 := by decide +kernel

private theorem ok_root_4_3_10_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.r T3_4.l.l T4_3.l.l T5_10.r.l suffix2750 = some suffix2751 := by decide +kernel

private theorem ok_root_4_3_10_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.r T3_4.l.l T4_3.l.l T5_10.r.r suffix2751 = some suffix2752 := by decide +kernel

private theorem ok_root_4_3_10_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.r T3_4.l.l T4_3.l.r T5_10.r.l suffix2752 = some suffix2753 := by decide +kernel

private theorem ok_root_4_3_10_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.r T3_4.l.l T4_3.l.r T5_10.r.r suffix2753 = some suffix2754 := by decide +kernel

private theorem ok_root_4_3_10_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.r T3_4.l.r T4_3.l.l T5_10.r.l suffix2754 = some suffix2755 := by decide +kernel

private theorem ok_root_4_3_10_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.r T3_4.l.r T4_3.l.l T5_10.r.r suffix2755 = some suffix2756 := by decide +kernel

private theorem ok_root_4_3_10_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.r T3_4.l.r T4_3.l.r T5_10.r.l suffix2756 = some suffix2779 := by decide +kernel

private theorem ok_root_4_3_10_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.r T3_4.l.r T4_3.l.r T5_10.r.r suffix2779 = some suffix2808 := by decide +kernel

private theorem ok_root_4_3_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_5.l T2_1.l T3_4.l T4_3.l T5_10.r suffix2457 = some suffix2808 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.l T3_4.l T4_3.l T5_10.r suffix2458 = some suffix2808
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2550)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2483)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2459)
            · exact ok_root_4_3_10_b1_b0
            · exact ok_root_4_3_10_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2473)
            · exact ok_root_4_3_10_b1_b2
            · exact ok_root_4_3_10_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
            · exact ok_root_4_3_10_b1_b4
            · exact ok_root_4_3_10_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2526)
            · exact ok_root_4_3_10_b1_b6
            · exact ok_root_4_3_10_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2617)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
            · exact ok_root_4_3_10_b1_b8
            · exact ok_root_4_3_10_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
            · exact ok_root_4_3_10_b1_b10
            · exact ok_root_4_3_10_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2650)
            · exact ok_root_4_3_10_b1_b12
            · exact ok_root_4_3_10_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2710)
            · exact ok_root_4_3_10_b1_b14
            · exact ok_root_4_3_10_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2746)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
            · exact ok_root_4_3_10_b1_b16
            · exact ok_root_4_3_10_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2745)
            · exact ok_root_4_3_10_b1_b18
            · exact ok_root_4_3_10_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2747)
            · exact ok_root_4_3_10_b1_b20
            · exact ok_root_4_3_10_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2749)
            · exact ok_root_4_3_10_b1_b22
            · exact ok_root_4_3_10_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2754)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2751)
            · exact ok_root_4_3_10_b1_b24
            · exact ok_root_4_3_10_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2753)
            · exact ok_root_4_3_10_b1_b26
            · exact ok_root_4_3_10_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2755)
            · exact ok_root_4_3_10_b1_b28
            · exact ok_root_4_3_10_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2779)
            · exact ok_root_4_3_10_b1_b30
            · exact ok_root_4_3_10_b1_b31

private theorem ok_root_4_3_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_5.l T2_1.l T3_4.l T4_3.r T5_10.l suffix2808 = some suffix2843 := by decide +kernel

private theorem ok_root_4_3_10_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.r.l T5_10.r.l suffix2844 = some suffix2845 := by decide +kernel

private theorem ok_root_4_3_10_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.r.l T5_10.r.r suffix2845 = some suffix2848 := by decide +kernel

private theorem ok_root_4_3_10_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.r.r T5_10.r.l suffix2848 = some suffix2848 := by decide +kernel

private theorem ok_root_4_3_10_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.l T4_3.r.r T5_10.r.r suffix2848 = some suffix2848 := by decide +kernel

private theorem ok_root_4_3_10_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.r.l T5_10.r.l suffix2848 = some suffix2855 := by decide +kernel

private theorem ok_root_4_3_10_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.r.l T5_10.r.r suffix2855 = some suffix2866 := by decide +kernel

private theorem ok_root_4_3_10_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.r.r T5_10.r.l suffix2866 = some suffix2866 := by decide +kernel

private theorem ok_root_4_3_10_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.l T3_4.l.r T4_3.r.r T5_10.r.r suffix2866 = some suffix2867 := by decide +kernel

private theorem ok_root_4_3_10_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.r T3_4.l.l T4_3.r.l T5_10.r.l suffix2867 = some suffix2887 := by decide +kernel

private theorem ok_root_4_3_10_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.r T3_4.l.l T4_3.r.l T5_10.r.r suffix2887 = some suffix2915 := by decide +kernel

private theorem ok_root_4_3_10_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.r T3_4.l.l T4_3.r.r T5_10.r.l suffix2915 = some suffix2917 := by decide +kernel

private theorem ok_root_4_3_10_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.r T3_4.l.l T4_3.r.r T5_10.r.r suffix2917 = some suffix2918 := by decide +kernel

private theorem ok_root_4_3_10_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.r T3_4.l.r T4_3.r.l T5_10.r.l suffix2918 = some suffix2951 := by decide +kernel

private theorem ok_root_4_3_10_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.r T3_4.l.r T4_3.r.l T5_10.r.r suffix2951 = some suffix2984 := by decide +kernel

private theorem ok_root_4_3_10_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.l.r T3_4.l.r T4_3.r.r T5_10.r.l suffix2984 = some suffix2993 := by decide +kernel

private theorem ok_root_4_3_10_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.l.r T3_4.l.r T4_3.r.r T5_10.r.r suffix2993 = some suffix3009 := by decide +kernel

private theorem ok_root_4_3_10_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.l T3_4.l.l T4_3.r.l T5_10.r.l suffix3009 = some suffix3009 := by decide +kernel

private theorem ok_root_4_3_10_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.l T3_4.l.l T4_3.r.l T5_10.r.r suffix3009 = some suffix3010 := by decide +kernel

private theorem ok_root_4_3_10_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.l T3_4.l.l T4_3.r.r T5_10.r.l suffix3010 = some suffix3010 := by decide +kernel

private theorem ok_root_4_3_10_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.l T3_4.l.l T4_3.r.r T5_10.r.r suffix3010 = some suffix3010 := by decide +kernel

private theorem ok_root_4_3_10_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.l T3_4.l.r T4_3.r.l T5_10.r.l suffix3010 = some suffix3011 := by decide +kernel

private theorem ok_root_4_3_10_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.l T3_4.l.r T4_3.r.l T5_10.r.r suffix3011 = some suffix3012 := by decide +kernel

private theorem ok_root_4_3_10_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.l T3_4.l.r T4_3.r.r T5_10.r.l suffix3012 = some suffix3012 := by decide +kernel

private theorem ok_root_4_3_10_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.l T3_4.l.r T4_3.r.r T5_10.r.r suffix3012 = some suffix3012 := by decide +kernel

private theorem ok_root_4_3_10_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.r T3_4.l.l T4_3.r.l T5_10.r.l suffix3012 = some suffix3020 := by decide +kernel

private theorem ok_root_4_3_10_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.r T3_4.l.l T4_3.r.l T5_10.r.r suffix3020 = some suffix3034 := by decide +kernel

private theorem ok_root_4_3_10_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.r T3_4.l.l T4_3.r.r T5_10.r.l suffix3034 = some suffix3035 := by decide +kernel

private theorem ok_root_4_3_10_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.r T3_4.l.l T4_3.r.r T5_10.r.r suffix3035 = some suffix3036 := by decide +kernel

private theorem ok_root_4_3_10_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.r T3_4.l.r T4_3.r.l T5_10.r.l suffix3036 = some suffix3057 := by decide +kernel

private theorem ok_root_4_3_10_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.r T3_4.l.r T4_3.r.l T5_10.r.r suffix3057 = some suffix3087 := by decide +kernel

private theorem ok_root_4_3_10_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.l.r T3_4.l.r T4_3.r.r T5_10.r.l suffix3087 = some suffix3090 := by decide +kernel

private theorem ok_root_4_3_10_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.l.r T3_4.l.r T4_3.r.r T5_10.r.r suffix3090 = some suffix3101 := by decide +kernel

private theorem ok_root_4_3_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_5.l T2_1.l T3_4.l T4_3.r T5_10.r suffix2843 = some suffix3101 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.l T3_4.l T4_3.r T5_10.r suffix2844 = some suffix3101
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3009)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
            · exact ok_root_4_3_10_b3_b0
            · exact ok_root_4_3_10_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
            · exact ok_root_4_3_10_b3_b2
            · exact ok_root_4_3_10_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2855)
            · exact ok_root_4_3_10_b3_b4
            · exact ok_root_4_3_10_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2866)
            · exact ok_root_4_3_10_b3_b6
            · exact ok_root_4_3_10_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2887)
            · exact ok_root_4_3_10_b3_b8
            · exact ok_root_4_3_10_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2917)
            · exact ok_root_4_3_10_b3_b10
            · exact ok_root_4_3_10_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
            · exact ok_root_4_3_10_b3_b12
            · exact ok_root_4_3_10_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2993)
            · exact ok_root_4_3_10_b3_b14
            · exact ok_root_4_3_10_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3009)
            · exact ok_root_4_3_10_b3_b16
            · exact ok_root_4_3_10_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
            · exact ok_root_4_3_10_b3_b18
            · exact ok_root_4_3_10_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
            · exact ok_root_4_3_10_b3_b20
            · exact ok_root_4_3_10_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
            · exact ok_root_4_3_10_b3_b22
            · exact ok_root_4_3_10_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3036)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
            · exact ok_root_4_3_10_b3_b24
            · exact ok_root_4_3_10_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
            · exact ok_root_4_3_10_b3_b26
            · exact ok_root_4_3_10_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3057)
            · exact ok_root_4_3_10_b3_b28
            · exact ok_root_4_3_10_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3090)
            · exact ok_root_4_3_10_b3_b30
            · exact ok_root_4_3_10_b3_b31

private theorem ok_root_4_3_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_1.l T3_4.r T4_3.l T5_10.l suffix3101 = some suffix3116 := by decide +kernel

private theorem ok_root_4_3_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_5.l T2_1.l T3_4.r T4_3.l T5_10.r suffix3116 = some suffix3265 := by decide +kernel

private theorem ok_root_4_3_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_5.l T2_1.l T3_4.r T4_3.r T5_10.l suffix3265 = some suffix3274 := by decide +kernel

private theorem ok_root_4_3_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_5.l T2_1.l T3_4.r T4_3.r T5_10.r suffix3274 = some suffix3413 := by decide +kernel

private theorem ok_root_4_3_10_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.l.l T5_10.l.l suffix3414 = some suffix3415 := by decide +kernel

private theorem ok_root_4_3_10_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.l.l T5_10.l.r suffix3415 = some suffix3416 := by decide +kernel

private theorem ok_root_4_3_10_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.l.r T5_10.l.l suffix3416 = some suffix3417 := by decide +kernel

private theorem ok_root_4_3_10_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.l.r T5_10.l.r suffix3417 = some suffix3450 := by decide +kernel

private theorem ok_root_4_3_10_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.l.l T5_10.l.l suffix3450 = some suffix3451 := by decide +kernel

private theorem ok_root_4_3_10_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.l.l T5_10.l.r suffix3451 = some suffix3482 := by decide +kernel

private theorem ok_root_4_3_10_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.l suffix3482 = some suffix3499 := by decide +kernel

private theorem ok_root_4_3_10_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.r suffix3499 = some suffix3532 := by decide +kernel

private theorem ok_root_4_3_10_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.l suffix3532 = some suffix3533 := by decide +kernel

private theorem ok_root_4_3_10_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.r suffix3533 = some suffix3534 := by decide +kernel

private theorem ok_root_4_3_10_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.l suffix3534 = some suffix3535 := by decide +kernel

private theorem ok_root_4_3_10_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.r suffix3535 = some suffix3567 := by decide +kernel

private theorem ok_root_4_3_10_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.l suffix3567 = some suffix3568 := by decide +kernel

private theorem ok_root_4_3_10_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.r suffix3568 = some suffix3595 := by decide +kernel

private theorem ok_root_4_3_10_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.l suffix3595 = some suffix3616 := by decide +kernel

private theorem ok_root_4_3_10_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.r suffix3616 = some suffix3649 := by decide +kernel

private theorem ok_root_4_3_10_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.l.l suffix3649 = some suffix3649 := by decide +kernel

private theorem ok_root_4_3_10_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.l.r suffix3649 = some suffix3650 := by decide +kernel

private theorem ok_root_4_3_10_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.l.l suffix3650 = some suffix3651 := by decide +kernel

private theorem ok_root_4_3_10_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.l.r suffix3651 = some suffix3652 := by decide +kernel

private theorem ok_root_4_3_10_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.l.l suffix3652 = some suffix3652 := by decide +kernel

private theorem ok_root_4_3_10_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.l.r suffix3652 = some suffix3653 := by decide +kernel

private theorem ok_root_4_3_10_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.l suffix3653 = some suffix3654 := by decide +kernel

private theorem ok_root_4_3_10_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.r suffix3654 = some suffix3673 := by decide +kernel

private theorem ok_root_4_3_10_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.l suffix3673 = some suffix3673 := by decide +kernel

private theorem ok_root_4_3_10_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.r suffix3673 = some suffix3674 := by decide +kernel

private theorem ok_root_4_3_10_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.l suffix3674 = some suffix3675 := by decide +kernel

private theorem ok_root_4_3_10_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.r suffix3675 = some suffix3676 := by decide +kernel

private theorem ok_root_4_3_10_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.l suffix3676 = some suffix3676 := by decide +kernel

private theorem ok_root_4_3_10_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.r suffix3676 = some suffix3677 := by decide +kernel

private theorem ok_root_4_3_10_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.l suffix3677 = some suffix3678 := by decide +kernel

private theorem ok_root_4_3_10_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.r suffix3678 = some suffix3698 := by decide +kernel

private theorem ok_root_4_3_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_1.r T3_4.l T4_3.l T5_10.l suffix3413 = some suffix3698 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_4.l T4_3.l T5_10.l suffix3414 = some suffix3698
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3649)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3532)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3450)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3415)
            · exact ok_root_4_3_10_b8_b0
            · exact ok_root_4_3_10_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3417)
            · exact ok_root_4_3_10_b8_b2
            · exact ok_root_4_3_10_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3451)
            · exact ok_root_4_3_10_b8_b4
            · exact ok_root_4_3_10_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3499)
            · exact ok_root_4_3_10_b8_b6
            · exact ok_root_4_3_10_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3533)
            · exact ok_root_4_3_10_b8_b8
            · exact ok_root_4_3_10_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3535)
            · exact ok_root_4_3_10_b8_b10
            · exact ok_root_4_3_10_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3568)
            · exact ok_root_4_3_10_b8_b12
            · exact ok_root_4_3_10_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3616)
            · exact ok_root_4_3_10_b8_b14
            · exact ok_root_4_3_10_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3649)
            · exact ok_root_4_3_10_b8_b16
            · exact ok_root_4_3_10_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
            · exact ok_root_4_3_10_b8_b18
            · exact ok_root_4_3_10_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
            · exact ok_root_4_3_10_b8_b20
            · exact ok_root_4_3_10_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3654)
            · exact ok_root_4_3_10_b8_b22
            · exact ok_root_4_3_10_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
            · exact ok_root_4_3_10_b8_b24
            · exact ok_root_4_3_10_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3675)
            · exact ok_root_4_3_10_b8_b26
            · exact ok_root_4_3_10_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3676)
            · exact ok_root_4_3_10_b8_b28
            · exact ok_root_4_3_10_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3678)
            · exact ok_root_4_3_10_b8_b30
            · exact ok_root_4_3_10_b8_b31

private theorem ok_root_4_3_10_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.l suffix3699 = some suffix3700 := by decide +kernel

private theorem ok_root_4_3_10_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.r suffix3700 = some suffix3701 := by decide +kernel

private theorem ok_root_4_3_10_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.l suffix3701 = some suffix3734 := by decide +kernel

private theorem ok_root_4_3_10_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.r suffix3734 = some suffix3767 := by decide +kernel

private theorem ok_root_4_3_10_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.l suffix3767 = some suffix3800 := by decide +kernel

private theorem ok_root_4_3_10_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.r suffix3800 = some suffix3833 := by decide +kernel

private theorem ok_root_4_3_10_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.l suffix3833 = some suffix3866 := by decide +kernel

private theorem ok_root_4_3_10_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.r suffix3866 = some suffix3899 := by decide +kernel

private theorem ok_root_4_3_10_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.l suffix3899 = some suffix3900 := by decide +kernel

private theorem ok_root_4_3_10_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.r suffix3900 = some suffix3901 := by decide +kernel

private theorem ok_root_4_3_10_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.l suffix3901 = some suffix3934 := by decide +kernel

private theorem ok_root_4_3_10_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.r suffix3934 = some suffix3967 := by decide +kernel

private theorem ok_root_4_3_10_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.l suffix3967 = some suffix4000 := by decide +kernel

private theorem ok_root_4_3_10_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.r suffix4000 = some suffix4032 := by decide +kernel

private theorem ok_root_4_3_10_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.l suffix4032 = some suffix4065 := by decide +kernel

private theorem ok_root_4_3_10_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.r suffix4065 = some suffix4098 := by decide +kernel

private theorem ok_root_4_3_10_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.l suffix4098 = some suffix4099 := by decide +kernel

private theorem ok_root_4_3_10_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.r suffix4099 = some suffix4100 := by decide +kernel

private theorem ok_root_4_3_10_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.l suffix4100 = some suffix4130 := by decide +kernel

private theorem ok_root_4_3_10_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.r suffix4130 = some suffix4131 := by decide +kernel

private theorem ok_root_4_3_10_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.l suffix4131 = some suffix4132 := by decide +kernel

private theorem ok_root_4_3_10_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.r suffix4132 = some suffix4133 := by decide +kernel

private theorem ok_root_4_3_10_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.l suffix4133 = some suffix4166 := by decide +kernel

private theorem ok_root_4_3_10_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.r suffix4166 = some suffix4199 := by decide +kernel

private theorem ok_root_4_3_10_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.l suffix4199 = some suffix4200 := by decide +kernel

private theorem ok_root_4_3_10_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.r suffix4200 = some suffix4201 := by decide +kernel

private theorem ok_root_4_3_10_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.l suffix4201 = some suffix4229 := by decide +kernel

private theorem ok_root_4_3_10_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.r suffix4229 = some suffix4230 := by decide +kernel

private theorem ok_root_4_3_10_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.l suffix4230 = some suffix4231 := by decide +kernel

private theorem ok_root_4_3_10_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.r suffix4231 = some suffix4232 := by decide +kernel

private theorem ok_root_4_3_10_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.l suffix4232 = some suffix4265 := by decide +kernel

private theorem ok_root_4_3_10_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.r suffix4265 = some suffix4298 := by decide +kernel

private theorem ok_root_4_3_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_5.l T2_1.r T3_4.l T4_3.l T5_10.r suffix3698 = some suffix4298 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_4.l T4_3.l T5_10.r suffix3699 = some suffix4298
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4098)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3899)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3767)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
            · exact ok_root_4_3_10_b9_b0
            · exact ok_root_4_3_10_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3734)
            · exact ok_root_4_3_10_b9_b2
            · exact ok_root_4_3_10_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
            · exact ok_root_4_3_10_b9_b4
            · exact ok_root_4_3_10_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3866)
            · exact ok_root_4_3_10_b9_b6
            · exact ok_root_4_3_10_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3900)
            · exact ok_root_4_3_10_b9_b8
            · exact ok_root_4_3_10_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3934)
            · exact ok_root_4_3_10_b9_b10
            · exact ok_root_4_3_10_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4000)
            · exact ok_root_4_3_10_b9_b12
            · exact ok_root_4_3_10_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
            · exact ok_root_4_3_10_b9_b14
            · exact ok_root_4_3_10_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4199)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4099)
            · exact ok_root_4_3_10_b9_b16
            · exact ok_root_4_3_10_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4130)
            · exact ok_root_4_3_10_b9_b18
            · exact ok_root_4_3_10_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4132)
            · exact ok_root_4_3_10_b9_b20
            · exact ok_root_4_3_10_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4166)
            · exact ok_root_4_3_10_b9_b22
            · exact ok_root_4_3_10_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4200)
            · exact ok_root_4_3_10_b9_b24
            · exact ok_root_4_3_10_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4229)
            · exact ok_root_4_3_10_b9_b26
            · exact ok_root_4_3_10_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4231)
            · exact ok_root_4_3_10_b9_b28
            · exact ok_root_4_3_10_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
            · exact ok_root_4_3_10_b9_b30
            · exact ok_root_4_3_10_b9_b31

private theorem ok_root_4_3_10_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.l T5_10.l.l suffix4299 = some suffix4300 := by decide +kernel

private theorem ok_root_4_3_10_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.l T5_10.l.r suffix4300 = some suffix4332 := by decide +kernel

private theorem ok_root_4_3_10_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.r T5_10.l.l suffix4332 = some suffix4332 := by decide +kernel

private theorem ok_root_4_3_10_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.r T5_10.l.r suffix4332 = some suffix4333 := by decide +kernel

private theorem ok_root_4_3_10_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.l T5_10.l.l suffix4333 = some suffix4334 := by decide +kernel

private theorem ok_root_4_3_10_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.l T5_10.l.r suffix4334 = some suffix4367 := by decide +kernel

private theorem ok_root_4_3_10_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.r T5_10.l.l suffix4367 = some suffix4367 := by decide +kernel

private theorem ok_root_4_3_10_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.r T5_10.l.r suffix4367 = some suffix4368 := by decide +kernel

private theorem ok_root_4_3_10_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.l T5_10.l.l suffix4368 = some suffix4369 := by decide +kernel

private theorem ok_root_4_3_10_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.l T5_10.l.r suffix4369 = some suffix4402 := by decide +kernel

private theorem ok_root_4_3_10_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.r T5_10.l.l suffix4402 = some suffix4403 := by decide +kernel

private theorem ok_root_4_3_10_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.r T5_10.l.r suffix4403 = some suffix4404 := by decide +kernel

private theorem ok_root_4_3_10_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.l T5_10.l.l suffix4404 = some suffix4405 := by decide +kernel

private theorem ok_root_4_3_10_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.l T5_10.l.r suffix4405 = some suffix4438 := by decide +kernel

private theorem ok_root_4_3_10_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.r T5_10.l.l suffix4438 = some suffix4439 := by decide +kernel

private theorem ok_root_4_3_10_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.r T5_10.l.r suffix4439 = some suffix4464 := by decide +kernel

private theorem ok_root_4_3_10_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.l T5_10.l.l suffix4464 = some suffix4465 := by decide +kernel

private theorem ok_root_4_3_10_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.l T5_10.l.r suffix4465 = some suffix4480 := by decide +kernel

private theorem ok_root_4_3_10_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.r T5_10.l.l suffix4480 = some suffix4480 := by decide +kernel

private theorem ok_root_4_3_10_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.r T5_10.l.r suffix4480 = some suffix4481 := by decide +kernel

private theorem ok_root_4_3_10_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.l T5_10.l.l suffix4481 = some suffix4482 := by decide +kernel

private theorem ok_root_4_3_10_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.l T5_10.l.r suffix4482 = some suffix4503 := by decide +kernel

private theorem ok_root_4_3_10_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.r T5_10.l.l suffix4503 = some suffix4503 := by decide +kernel

private theorem ok_root_4_3_10_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.r T5_10.l.r suffix4503 = some suffix4504 := by decide +kernel

private theorem ok_root_4_3_10_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.l T5_10.l.l suffix4504 = some suffix4505 := by decide +kernel

private theorem ok_root_4_3_10_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.l T5_10.l.r suffix4505 = some suffix4526 := by decide +kernel

private theorem ok_root_4_3_10_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.r T5_10.l.l suffix4526 = some suffix4526 := by decide +kernel

private theorem ok_root_4_3_10_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.r T5_10.l.r suffix4526 = some suffix4527 := by decide +kernel

private theorem ok_root_4_3_10_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.l T5_10.l.l suffix4527 = some suffix4528 := by decide +kernel

private theorem ok_root_4_3_10_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.l T5_10.l.r suffix4528 = some suffix4553 := by decide +kernel

private theorem ok_root_4_3_10_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.r T5_10.l.l suffix4553 = some suffix4554 := by decide +kernel

private theorem ok_root_4_3_10_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.r T5_10.l.r suffix4554 = some suffix4573 := by decide +kernel

private theorem ok_root_4_3_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_5.l T2_1.r T3_4.l T4_3.r T5_10.l suffix4298 = some suffix4573 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_4.l T4_3.r T5_10.l suffix4299 = some suffix4573
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4464)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4368)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4300)
            · exact ok_root_4_3_10_b10_b0
            · exact ok_root_4_3_10_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
            · exact ok_root_4_3_10_b10_b2
            · exact ok_root_4_3_10_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
            · exact ok_root_4_3_10_b10_b4
            · exact ok_root_4_3_10_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4367)
            · exact ok_root_4_3_10_b10_b6
            · exact ok_root_4_3_10_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4369)
            · exact ok_root_4_3_10_b10_b8
            · exact ok_root_4_3_10_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4403)
            · exact ok_root_4_3_10_b10_b10
            · exact ok_root_4_3_10_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4405)
            · exact ok_root_4_3_10_b10_b12
            · exact ok_root_4_3_10_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4439)
            · exact ok_root_4_3_10_b10_b14
            · exact ok_root_4_3_10_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4465)
            · exact ok_root_4_3_10_b10_b16
            · exact ok_root_4_3_10_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4480)
            · exact ok_root_4_3_10_b10_b18
            · exact ok_root_4_3_10_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4482)
            · exact ok_root_4_3_10_b10_b20
            · exact ok_root_4_3_10_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4503)
            · exact ok_root_4_3_10_b10_b22
            · exact ok_root_4_3_10_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4527)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4505)
            · exact ok_root_4_3_10_b10_b24
            · exact ok_root_4_3_10_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4526)
            · exact ok_root_4_3_10_b10_b26
            · exact ok_root_4_3_10_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4528)
            · exact ok_root_4_3_10_b10_b28
            · exact ok_root_4_3_10_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4554)
            · exact ok_root_4_3_10_b10_b30
            · exact ok_root_4_3_10_b10_b31

private theorem ok_root_4_3_10_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.l T5_10.r.l suffix4574 = some suffix4607 := by decide +kernel

private theorem ok_root_4_3_10_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.l T5_10.r.r suffix4607 = some suffix4640 := by decide +kernel

private theorem ok_root_4_3_10_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.r T5_10.r.l suffix4640 = some suffix4657 := by decide +kernel

private theorem ok_root_4_3_10_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.r T5_10.r.r suffix4657 = some suffix4658 := by decide +kernel

private theorem ok_root_4_3_10_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.l T5_10.r.l suffix4658 = some suffix4691 := by decide +kernel

private theorem ok_root_4_3_10_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.l T5_10.r.r suffix4691 = some suffix4724 := by decide +kernel

private theorem ok_root_4_3_10_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.r T5_10.r.l suffix4724 = some suffix4753 := by decide +kernel

private theorem ok_root_4_3_10_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.r T5_10.r.r suffix4753 = some suffix4786 := by decide +kernel

private theorem ok_root_4_3_10_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.l T5_10.r.l suffix4786 = some suffix4819 := by decide +kernel

private theorem ok_root_4_3_10_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.l T5_10.r.r suffix4819 = some suffix4852 := by decide +kernel

private theorem ok_root_4_3_10_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.r T5_10.r.l suffix4852 = some suffix4878 := by decide +kernel

private theorem ok_root_4_3_10_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.r T5_10.r.r suffix4878 = some suffix4879 := by decide +kernel

private theorem ok_root_4_3_10_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.l T5_10.r.l suffix4879 = some suffix4912 := by decide +kernel

private theorem ok_root_4_3_10_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.l T5_10.r.r suffix4912 = some suffix4945 := by decide +kernel

private theorem ok_root_4_3_10_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.r T5_10.r.l suffix4945 = some suffix4978 := by decide +kernel

private theorem ok_root_4_3_10_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.r T5_10.r.r suffix4978 = some suffix5011 := by decide +kernel

private theorem ok_root_4_3_10_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.l T5_10.r.l suffix5011 = some suffix5041 := by decide +kernel

private theorem ok_root_4_3_10_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.l T5_10.r.r suffix5041 = some suffix5074 := by decide +kernel

private theorem ok_root_4_3_10_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.r T5_10.r.l suffix5074 = some suffix5082 := by decide +kernel

private theorem ok_root_4_3_10_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.r T5_10.r.r suffix5082 = some suffix5101 := by decide +kernel

private theorem ok_root_4_3_10_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.l T5_10.r.l suffix5101 = some suffix5134 := by decide +kernel

private theorem ok_root_4_3_10_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.l T5_10.r.r suffix5134 = some suffix5167 := by decide +kernel

private theorem ok_root_4_3_10_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.r T5_10.r.l suffix5167 = some suffix5193 := by decide +kernel

private theorem ok_root_4_3_10_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.r T5_10.r.r suffix5193 = some suffix5226 := by decide +kernel

private theorem ok_root_4_3_10_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.l T5_10.r.l suffix5226 = some suffix5259 := by decide +kernel

private theorem ok_root_4_3_10_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.l T5_10.r.r suffix5259 = some suffix5292 := by decide +kernel

private theorem ok_root_4_3_10_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.r T5_10.r.l suffix5292 = some suffix5319 := by decide +kernel

private theorem ok_root_4_3_10_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.r T5_10.r.r suffix5319 = some suffix5347 := by decide +kernel

private theorem ok_root_4_3_10_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.l T5_10.r.l suffix5347 = some suffix5380 := by decide +kernel

private theorem ok_root_4_3_10_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.l T5_10.r.r suffix5380 = some suffix5413 := by decide +kernel

private theorem ok_root_4_3_10_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.r T5_10.r.l suffix5413 = some suffix5446 := by decide +kernel

private theorem ok_root_4_3_10_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.r T5_10.r.r suffix5446 = some suffix5479 := by decide +kernel

private theorem ok_root_4_3_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_5.l T2_1.r T3_4.l T4_3.r T5_10.r suffix4573 = some suffix5479 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_4.l T4_3.r T5_10.r suffix4574 = some suffix5479
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5011)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4786)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4658)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4607)
            · exact ok_root_4_3_10_b11_b0
            · exact ok_root_4_3_10_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4657)
            · exact ok_root_4_3_10_b11_b2
            · exact ok_root_4_3_10_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4691)
            · exact ok_root_4_3_10_b11_b4
            · exact ok_root_4_3_10_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
            · exact ok_root_4_3_10_b11_b6
            · exact ok_root_4_3_10_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4879)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4819)
            · exact ok_root_4_3_10_b11_b8
            · exact ok_root_4_3_10_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4878)
            · exact ok_root_4_3_10_b11_b10
            · exact ok_root_4_3_10_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4912)
            · exact ok_root_4_3_10_b11_b12
            · exact ok_root_4_3_10_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4978)
            · exact ok_root_4_3_10_b11_b14
            · exact ok_root_4_3_10_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5226)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5041)
            · exact ok_root_4_3_10_b11_b16
            · exact ok_root_4_3_10_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5082)
            · exact ok_root_4_3_10_b11_b18
            · exact ok_root_4_3_10_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5134)
            · exact ok_root_4_3_10_b11_b20
            · exact ok_root_4_3_10_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5193)
            · exact ok_root_4_3_10_b11_b22
            · exact ok_root_4_3_10_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5259)
            · exact ok_root_4_3_10_b11_b24
            · exact ok_root_4_3_10_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5319)
            · exact ok_root_4_3_10_b11_b26
            · exact ok_root_4_3_10_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5380)
            · exact ok_root_4_3_10_b11_b28
            · exact ok_root_4_3_10_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5446)
            · exact ok_root_4_3_10_b11_b30
            · exact ok_root_4_3_10_b11_b31

private theorem ok_root_4_3_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_1.r T3_4.r T4_3.l T5_10.l suffix5479 = some suffix5593 := by decide +kernel

private theorem ok_root_4_3_10_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.l.l T5_10.r.l suffix5594 = some suffix5625 := by decide +kernel

private theorem ok_root_4_3_10_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.l.l T5_10.r.r suffix5625 = some suffix5658 := by decide +kernel

private theorem ok_root_4_3_10_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.l.r T5_10.r.l suffix5658 = some suffix5691 := by decide +kernel

private theorem ok_root_4_3_10_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.l.r T5_10.r.r suffix5691 = some suffix5724 := by decide +kernel

private theorem ok_root_4_3_10_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.l.l T5_10.r.l suffix5724 = some suffix5725 := by decide +kernel

private theorem ok_root_4_3_10_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.l.l T5_10.r.r suffix5725 = some suffix5726 := by decide +kernel

private theorem ok_root_4_3_10_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.l.r T5_10.r.l suffix5726 = some suffix5727 := by decide +kernel

private theorem ok_root_4_3_10_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.l.r T5_10.r.r suffix5727 = some suffix5728 := by decide +kernel

private theorem ok_root_4_3_10_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.r.l T4_3.l.l T5_10.r.l suffix5728 = some suffix5758 := by decide +kernel

private theorem ok_root_4_3_10_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.r.l T4_3.l.l T5_10.r.r suffix5758 = some suffix5789 := by decide +kernel

private theorem ok_root_4_3_10_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.r.l T4_3.l.r T5_10.r.l suffix5789 = some suffix5822 := by decide +kernel

private theorem ok_root_4_3_10_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.r.l T4_3.l.r T5_10.r.r suffix5822 = some suffix5855 := by decide +kernel

private theorem ok_root_4_3_10_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.r.r T4_3.l.l T5_10.r.l suffix5855 = some suffix5856 := by decide +kernel

private theorem ok_root_4_3_10_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.r.r T4_3.l.l T5_10.r.r suffix5856 = some suffix5857 := by decide +kernel

private theorem ok_root_4_3_10_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.r.r T4_3.l.r T5_10.r.l suffix5857 = some suffix5858 := by decide +kernel

private theorem ok_root_4_3_10_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.r.r T4_3.l.r T5_10.r.r suffix5858 = some suffix5859 := by decide +kernel

private theorem ok_root_4_3_10_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.r.l T4_3.l.l T5_10.r.l suffix5859 = some suffix5860 := by decide +kernel

private theorem ok_root_4_3_10_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.r.l T4_3.l.l T5_10.r.r suffix5860 = some suffix5861 := by decide +kernel

private theorem ok_root_4_3_10_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.r.l T4_3.l.r T5_10.r.l suffix5861 = some suffix5889 := by decide +kernel

private theorem ok_root_4_3_10_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.r.l T4_3.l.r T5_10.r.r suffix5889 = some suffix5922 := by decide +kernel

private theorem ok_root_4_3_10_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.r.r T4_3.l.l T5_10.r.l suffix5922 = some suffix5922 := by decide +kernel

private theorem ok_root_4_3_10_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.r.r T4_3.l.l T5_10.r.r suffix5922 = some suffix5923 := by decide +kernel

private theorem ok_root_4_3_10_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.r.r T4_3.l.r T5_10.r.l suffix5923 = some suffix5924 := by decide +kernel

private theorem ok_root_4_3_10_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.r.r T4_3.l.r T5_10.r.r suffix5924 = some suffix5925 := by decide +kernel

private theorem ok_root_4_3_10_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.r.l T4_3.l.l T5_10.r.l suffix5925 = some suffix5926 := by decide +kernel

private theorem ok_root_4_3_10_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.r.l T4_3.l.l T5_10.r.r suffix5926 = some suffix5927 := by decide +kernel

private theorem ok_root_4_3_10_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.r.l T4_3.l.r T5_10.r.l suffix5927 = some suffix5958 := by decide +kernel

private theorem ok_root_4_3_10_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.r.l T4_3.l.r T5_10.r.r suffix5958 = some suffix5991 := by decide +kernel

private theorem ok_root_4_3_10_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.r.r T4_3.l.l T5_10.r.l suffix5991 = some suffix5991 := by decide +kernel

private theorem ok_root_4_3_10_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.r.r T4_3.l.l T5_10.r.r suffix5991 = some suffix5992 := by decide +kernel

private theorem ok_root_4_3_10_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.r.r T4_3.l.r T5_10.r.l suffix5992 = some suffix5993 := by decide +kernel

private theorem ok_root_4_3_10_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.r.r T4_3.l.r T5_10.r.r suffix5993 = some suffix5994 := by decide +kernel

private theorem ok_root_4_3_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_5.l T2_1.r T3_4.r T4_3.l T5_10.r suffix5593 = some suffix5994 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_4.r T4_3.l T5_10.r suffix5594 = some suffix5994
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5859)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5728)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5625)
            · exact ok_root_4_3_10_b13_b0
            · exact ok_root_4_3_10_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5691)
            · exact ok_root_4_3_10_b13_b2
            · exact ok_root_4_3_10_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5725)
            · exact ok_root_4_3_10_b13_b4
            · exact ok_root_4_3_10_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5727)
            · exact ok_root_4_3_10_b13_b6
            · exact ok_root_4_3_10_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5855)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5758)
            · exact ok_root_4_3_10_b13_b8
            · exact ok_root_4_3_10_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5822)
            · exact ok_root_4_3_10_b13_b10
            · exact ok_root_4_3_10_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5856)
            · exact ok_root_4_3_10_b13_b12
            · exact ok_root_4_3_10_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5858)
            · exact ok_root_4_3_10_b13_b14
            · exact ok_root_4_3_10_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5860)
            · exact ok_root_4_3_10_b13_b16
            · exact ok_root_4_3_10_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5889)
            · exact ok_root_4_3_10_b13_b18
            · exact ok_root_4_3_10_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5922)
            · exact ok_root_4_3_10_b13_b20
            · exact ok_root_4_3_10_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5924)
            · exact ok_root_4_3_10_b13_b22
            · exact ok_root_4_3_10_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5991)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5926)
            · exact ok_root_4_3_10_b13_b24
            · exact ok_root_4_3_10_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5958)
            · exact ok_root_4_3_10_b13_b26
            · exact ok_root_4_3_10_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5991)
            · exact ok_root_4_3_10_b13_b28
            · exact ok_root_4_3_10_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5993)
            · exact ok_root_4_3_10_b13_b30
            · exact ok_root_4_3_10_b13_b31

private theorem ok_root_4_3_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_5.l T2_1.r T3_4.r T4_3.r T5_10.l suffix5994 = some suffix6114 := by decide +kernel

private theorem ok_root_4_3_10_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.l T5_10.r.l suffix6115 = some suffix6148 := by decide +kernel

private theorem ok_root_4_3_10_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.l T5_10.r.r suffix6148 = some suffix6181 := by decide +kernel

private theorem ok_root_4_3_10_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.r T5_10.r.l suffix6181 = some suffix6207 := by decide +kernel

private theorem ok_root_4_3_10_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.r T5_10.r.r suffix6207 = some suffix6240 := by decide +kernel

private theorem ok_root_4_3_10_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.r.l T5_10.r.l suffix6240 = some suffix6241 := by decide +kernel

private theorem ok_root_4_3_10_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.r.l T5_10.r.r suffix6241 = some suffix6242 := by decide +kernel

private theorem ok_root_4_3_10_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.r.r T5_10.r.l suffix6242 = some suffix6243 := by decide +kernel

private theorem ok_root_4_3_10_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.r.r T5_10.r.r suffix6243 = some suffix6244 := by decide +kernel

private theorem ok_root_4_3_10_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.r.l T4_3.r.l T5_10.r.l suffix6244 = some suffix6277 := by decide +kernel

private theorem ok_root_4_3_10_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.r.l T4_3.r.l T5_10.r.r suffix6277 = some suffix6310 := by decide +kernel

private theorem ok_root_4_3_10_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.r.l T4_3.r.r T5_10.r.l suffix6310 = some suffix6343 := by decide +kernel

private theorem ok_root_4_3_10_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.r.l T4_3.r.r T5_10.r.r suffix6343 = some suffix6376 := by decide +kernel

private theorem ok_root_4_3_10_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.r.r T4_3.r.l T5_10.r.l suffix6376 = some suffix6377 := by decide +kernel

private theorem ok_root_4_3_10_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.r.r T4_3.r.l T5_10.r.r suffix6377 = some suffix6378 := by decide +kernel

private theorem ok_root_4_3_10_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_1.r.r T3_4.r.r T4_3.r.r T5_10.r.l suffix6378 = some suffix6379 := by decide +kernel

private theorem ok_root_4_3_10_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_1.r.r T3_4.r.r T4_3.r.r T5_10.r.r suffix6379 = some suffix6380 := by decide +kernel

private theorem ok_root_4_3_10_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.r.l T4_3.r.l T5_10.r.l suffix6380 = some suffix6410 := by decide +kernel

private theorem ok_root_4_3_10_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.r.l T4_3.r.l T5_10.r.r suffix6410 = some suffix6443 := by decide +kernel

private theorem ok_root_4_3_10_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.r.l T4_3.r.r T5_10.r.l suffix6443 = some suffix6460 := by decide +kernel

private theorem ok_root_4_3_10_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.r.l T4_3.r.r T5_10.r.r suffix6460 = some suffix6492 := by decide +kernel

private theorem ok_root_4_3_10_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.r.r T4_3.r.l T5_10.r.l suffix6492 = some suffix6493 := by decide +kernel

private theorem ok_root_4_3_10_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.r.r T4_3.r.l T5_10.r.r suffix6493 = some suffix6494 := by decide +kernel

private theorem ok_root_4_3_10_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.l T3_4.r.r T4_3.r.r T5_10.r.l suffix6494 = some suffix6495 := by decide +kernel

private theorem ok_root_4_3_10_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.l T3_4.r.r T4_3.r.r T5_10.r.r suffix6495 = some suffix6496 := by decide +kernel

private theorem ok_root_4_3_10_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.r.l T4_3.r.l T5_10.r.l suffix6496 = some suffix6529 := by decide +kernel

private theorem ok_root_4_3_10_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.r.l T4_3.r.l T5_10.r.r suffix6529 = some suffix6562 := by decide +kernel

private theorem ok_root_4_3_10_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.r.l T4_3.r.r T5_10.r.l suffix6562 = some suffix6592 := by decide +kernel

private theorem ok_root_4_3_10_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.r.l T4_3.r.r T5_10.r.r suffix6592 = some suffix6625 := by decide +kernel

private theorem ok_root_4_3_10_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.r.r T4_3.r.l T5_10.r.l suffix6625 = some suffix6626 := by decide +kernel

private theorem ok_root_4_3_10_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.r.r T4_3.r.l T5_10.r.r suffix6626 = some suffix6627 := by decide +kernel

private theorem ok_root_4_3_10_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_1.r.r T3_4.r.r T4_3.r.r T5_10.r.l suffix6627 = some suffix6628 := by decide +kernel

private theorem ok_root_4_3_10_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_1.r.r T3_4.r.r T4_3.r.r T5_10.r.r suffix6628 = some suffix6629 := by decide +kernel

private theorem ok_root_4_3_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_5.l T2_1.r T3_4.r T4_3.r T5_10.r suffix6114 = some suffix6629 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_4.r T4_3.r T5_10.r suffix6115 = some suffix6629
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6380)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6244)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6240)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6148)
            · exact ok_root_4_3_10_b15_b0
            · exact ok_root_4_3_10_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6207)
            · exact ok_root_4_3_10_b15_b2
            · exact ok_root_4_3_10_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6241)
            · exact ok_root_4_3_10_b15_b4
            · exact ok_root_4_3_10_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6243)
            · exact ok_root_4_3_10_b15_b6
            · exact ok_root_4_3_10_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6376)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6277)
            · exact ok_root_4_3_10_b15_b8
            · exact ok_root_4_3_10_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6343)
            · exact ok_root_4_3_10_b15_b10
            · exact ok_root_4_3_10_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6377)
            · exact ok_root_4_3_10_b15_b12
            · exact ok_root_4_3_10_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6379)
            · exact ok_root_4_3_10_b15_b14
            · exact ok_root_4_3_10_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6496)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6492)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6410)
            · exact ok_root_4_3_10_b15_b16
            · exact ok_root_4_3_10_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6460)
            · exact ok_root_4_3_10_b15_b18
            · exact ok_root_4_3_10_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6493)
            · exact ok_root_4_3_10_b15_b20
            · exact ok_root_4_3_10_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6495)
            · exact ok_root_4_3_10_b15_b22
            · exact ok_root_4_3_10_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6625)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6529)
            · exact ok_root_4_3_10_b15_b24
            · exact ok_root_4_3_10_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6592)
            · exact ok_root_4_3_10_b15_b26
            · exact ok_root_4_3_10_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6626)
            · exact ok_root_4_3_10_b15_b28
            · exact ok_root_4_3_10_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6628)
            · exact ok_root_4_3_10_b15_b30
            · exact ok_root_4_3_10_b15_b31

private theorem ok_root_4_3_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_5.r T2_1.l T3_4.l T4_3.l T5_10.l suffix6629 = some suffix6630 := by decide +kernel

private theorem ok_root_4_3_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_5.r T2_1.l T3_4.l T4_3.l T5_10.r suffix6630 = some suffix6635 := by decide +kernel

private theorem ok_root_4_3_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_5.r T2_1.l T3_4.l T4_3.r T5_10.l suffix6635 = some suffix6636 := by decide +kernel

private theorem ok_root_4_3_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_5.r T2_1.l T3_4.l T4_3.r T5_10.r suffix6636 = some suffix6649 := by decide +kernel

private theorem ok_root_4_3_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_5.r T2_1.l T3_4.r T4_3.l T5_10.l suffix6649 = some suffix6649 := by decide +kernel

private theorem ok_root_4_3_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_5.r T2_1.l T3_4.r T4_3.l T5_10.r suffix6649 = some suffix6650 := by decide +kernel

private theorem ok_root_4_3_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_5.r T2_1.l T3_4.r T4_3.r T5_10.l suffix6650 = some suffix6650 := by decide +kernel

private theorem ok_root_4_3_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_5.r T2_1.l T3_4.r T4_3.r T5_10.r suffix6650 = some suffix6653 := by decide +kernel

private theorem ok_root_4_3_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_5.r T2_1.r T3_4.l T4_3.l T5_10.l suffix6653 = some suffix6654 := by decide +kernel

private theorem ok_root_4_3_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_5.r T2_1.r T3_4.l T4_3.l T5_10.r suffix6654 = some suffix6663 := by decide +kernel

private theorem ok_root_4_3_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_5.r T2_1.r T3_4.l T4_3.r T5_10.l suffix6663 = some suffix6670 := by decide +kernel

private theorem ok_root_4_3_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_5.r T2_1.r T3_4.l T4_3.r T5_10.r suffix6670 = some suffix6903 := by decide +kernel

private theorem ok_root_4_3_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_5.r T2_1.r T3_4.r T4_3.l T5_10.l suffix6903 = some suffix6904 := by decide +kernel

private theorem ok_root_4_3_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_5.r T2_1.r T3_4.r T4_3.l T5_10.r suffix6904 = some suffix6911 := by decide +kernel

private theorem ok_root_4_3_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_5.r T2_1.r T3_4.r T4_3.r T5_10.l suffix6911 = some suffix6914 := by decide +kernel

private theorem ok_root_4_3_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_5.r T2_1.r T3_4.r T4_3.r T5_10.r suffix6914 = some suffix7046 := by decide +kernel

private theorem ok_root_4_3_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_4.v).add T4_3.v).add T5_10.v) T1_5 T2_1 T3_4 T4_3 T5_10 suffix2353 = some suffix7046 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_1 T3_4 T4_3 T5_10 suffix2354 = some suffix7046
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6629)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3413)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2457)
            · exact ok_root_4_3_10_b0
            · exact ok_root_4_3_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
            · exact ok_root_4_3_10_b2
            · exact ok_root_4_3_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3116)
            · exact ok_root_4_3_10_b4
            · exact ok_root_4_3_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
            · exact ok_root_4_3_10_b6
            · exact ok_root_4_3_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3698)
            · exact ok_root_4_3_10_b8
            · exact ok_root_4_3_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4573)
            · exact ok_root_4_3_10_b10
            · exact ok_root_4_3_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5593)
            · exact ok_root_4_3_10_b12
            · exact ok_root_4_3_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6114)
            · exact ok_root_4_3_10_b14
            · exact ok_root_4_3_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6653)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6630)
            · exact ok_root_4_3_10_b16
            · exact ok_root_4_3_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6636)
            · exact ok_root_4_3_10_b18
            · exact ok_root_4_3_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6649)
            · exact ok_root_4_3_10_b20
            · exact ok_root_4_3_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6650)
            · exact ok_root_4_3_10_b22
            · exact ok_root_4_3_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6903)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6654)
            · exact ok_root_4_3_10_b24
            · exact ok_root_4_3_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6670)
            · exact ok_root_4_3_10_b26
            · exact ok_root_4_3_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6904)
            · exact ok_root_4_3_10_b28
            · exact ok_root_4_3_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6914)
            · exact ok_root_4_3_10_b30
            · exact ok_root_4_3_10_b31

private theorem ok_root_4_3_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_1.l T3_4.l T4_3.l T5_11.l suffix7047 = some suffix7115 := by decide +kernel

private theorem ok_root_4_3_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_1.l T3_4.l T4_3.l T5_11.r suffix7115 = some suffix7116 := by decide +kernel

private theorem ok_root_4_3_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_1.l T3_4.l T4_3.r T5_11.l suffix7116 = some suffix7225 := by decide +kernel

private theorem ok_root_4_3_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_1.l T3_4.l T4_3.r T5_11.r suffix7225 = some suffix7226 := by decide +kernel

private theorem ok_root_4_3_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_1.l T3_4.r T4_3.l T5_11.l suffix7226 = some suffix7275 := by decide +kernel

private theorem ok_root_4_3_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_1.l T3_4.r T4_3.l T5_11.r suffix7275 = some suffix7276 := by decide +kernel

private theorem ok_root_4_3_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_1.l T3_4.r T4_3.r T5_11.l suffix7276 = some suffix7412 := by decide +kernel

private theorem ok_root_4_3_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_1.l T3_4.r T4_3.r T5_11.r suffix7412 = some suffix7419 := by decide +kernel

private theorem ok_root_4_3_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_1.r T3_4.l T4_3.l T5_11.l suffix7419 = some suffix7599 := by decide +kernel

private theorem ok_root_4_3_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_1.r T3_4.l T4_3.l T5_11.r suffix7599 = some suffix7600 := by decide +kernel

private theorem ok_root_4_3_11_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.l T5_11.l.l suffix7601 = some suffix7626 := by decide +kernel

private theorem ok_root_4_3_11_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.l T5_11.l.r suffix7626 = some suffix7627 := by decide +kernel

private theorem ok_root_4_3_11_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.r T5_11.l.l suffix7627 = some suffix7628 := by decide +kernel

private theorem ok_root_4_3_11_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.r T5_11.l.r suffix7628 = some suffix7629 := by decide +kernel

private theorem ok_root_4_3_11_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.l T5_11.l.l suffix7629 = some suffix7662 := by decide +kernel

private theorem ok_root_4_3_11_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.l T5_11.l.r suffix7662 = some suffix7686 := by decide +kernel

private theorem ok_root_4_3_11_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.r T5_11.l.l suffix7686 = some suffix7717 := by decide +kernel

private theorem ok_root_4_3_11_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.r T5_11.l.r suffix7717 = some suffix7728 := by decide +kernel

private theorem ok_root_4_3_11_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.l T5_11.l.l suffix7728 = some suffix7750 := by decide +kernel

private theorem ok_root_4_3_11_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.l T5_11.l.r suffix7750 = some suffix7751 := by decide +kernel

private theorem ok_root_4_3_11_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.r T5_11.l.l suffix7751 = some suffix7752 := by decide +kernel

private theorem ok_root_4_3_11_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.r T5_11.l.r suffix7752 = some suffix7752 := by decide +kernel

private theorem ok_root_4_3_11_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.l T5_11.l.l suffix7752 = some suffix7785 := by decide +kernel

private theorem ok_root_4_3_11_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.l T5_11.l.r suffix7785 = some suffix7786 := by decide +kernel

private theorem ok_root_4_3_11_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.r T5_11.l.l suffix7786 = some suffix7811 := by decide +kernel

private theorem ok_root_4_3_11_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.r T5_11.l.r suffix7811 = some suffix7812 := by decide +kernel

private theorem ok_root_4_3_11_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.l T5_11.l.l suffix7812 = some suffix7835 := by decide +kernel

private theorem ok_root_4_3_11_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.l T5_11.l.r suffix7835 = some suffix7836 := by decide +kernel

private theorem ok_root_4_3_11_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.r T5_11.l.l suffix7836 = some suffix7847 := by decide +kernel

private theorem ok_root_4_3_11_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.r T5_11.l.r suffix7847 = some suffix7848 := by decide +kernel

private theorem ok_root_4_3_11_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.l T5_11.l.l suffix7848 = some suffix7881 := by decide +kernel

private theorem ok_root_4_3_11_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.l T5_11.l.r suffix7881 = some suffix7882 := by decide +kernel

private theorem ok_root_4_3_11_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.r T5_11.l.l suffix7882 = some suffix7915 := by decide +kernel

private theorem ok_root_4_3_11_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.r T5_11.l.r suffix7915 = some suffix7916 := by decide +kernel

private theorem ok_root_4_3_11_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.l T5_11.l.l suffix7916 = some suffix7940 := by decide +kernel

private theorem ok_root_4_3_11_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.l T5_11.l.r suffix7940 = some suffix7941 := by decide +kernel

private theorem ok_root_4_3_11_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.r T5_11.l.l suffix7941 = some suffix7960 := by decide +kernel

private theorem ok_root_4_3_11_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.r T5_11.l.r suffix7960 = some suffix7961 := by decide +kernel

private theorem ok_root_4_3_11_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.l T5_11.l.l suffix7961 = some suffix7994 := by decide +kernel

private theorem ok_root_4_3_11_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.l T5_11.l.r suffix7994 = some suffix7995 := by decide +kernel

private theorem ok_root_4_3_11_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.r T5_11.l.l suffix7995 = some suffix8028 := by decide +kernel

private theorem ok_root_4_3_11_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.r T5_11.l.r suffix8028 = some suffix8029 := by decide +kernel

private theorem ok_root_4_3_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_1.r T3_4.l T4_3.r T5_11.l suffix7600 = some suffix8029 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_4.l T4_3.r T5_11.l suffix7601 = some suffix8029
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7812)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7728)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7626)
            · exact ok_root_4_3_11_b10_b0
            · exact ok_root_4_3_11_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7628)
            · exact ok_root_4_3_11_b10_b2
            · exact ok_root_4_3_11_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7662)
            · exact ok_root_4_3_11_b10_b4
            · exact ok_root_4_3_11_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7717)
            · exact ok_root_4_3_11_b10_b6
            · exact ok_root_4_3_11_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7752)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7750)
            · exact ok_root_4_3_11_b10_b8
            · exact ok_root_4_3_11_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7752)
            · exact ok_root_4_3_11_b10_b10
            · exact ok_root_4_3_11_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7785)
            · exact ok_root_4_3_11_b10_b12
            · exact ok_root_4_3_11_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7811)
            · exact ok_root_4_3_11_b10_b14
            · exact ok_root_4_3_11_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7916)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7848)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7835)
            · exact ok_root_4_3_11_b10_b16
            · exact ok_root_4_3_11_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7847)
            · exact ok_root_4_3_11_b10_b18
            · exact ok_root_4_3_11_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7881)
            · exact ok_root_4_3_11_b10_b20
            · exact ok_root_4_3_11_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7915)
            · exact ok_root_4_3_11_b10_b22
            · exact ok_root_4_3_11_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7940)
            · exact ok_root_4_3_11_b10_b24
            · exact ok_root_4_3_11_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7960)
            · exact ok_root_4_3_11_b10_b26
            · exact ok_root_4_3_11_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7994)
            · exact ok_root_4_3_11_b10_b28
            · exact ok_root_4_3_11_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8028)
            · exact ok_root_4_3_11_b10_b30
            · exact ok_root_4_3_11_b10_b31

private theorem ok_root_4_3_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_1.r T3_4.l T4_3.r T5_11.r suffix8029 = some suffix8036 := by decide +kernel

private theorem ok_root_4_3_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_1.r T3_4.r T4_3.l T5_11.l suffix8036 = some suffix8162 := by decide +kernel

private theorem ok_root_4_3_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_1.r T3_4.r T4_3.l T5_11.r suffix8162 = some suffix8163 := by decide +kernel

private theorem ok_root_4_3_11_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.l T5_11.l.l suffix8164 = some suffix8197 := by decide +kernel

private theorem ok_root_4_3_11_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.l T5_11.l.r suffix8197 = some suffix8230 := by decide +kernel

private theorem ok_root_4_3_11_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.r T5_11.l.l suffix8230 = some suffix8263 := by decide +kernel

private theorem ok_root_4_3_11_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.r T5_11.l.r suffix8263 = some suffix8287 := by decide +kernel

private theorem ok_root_4_3_11_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.r.l T5_11.l.l suffix8287 = some suffix8288 := by decide +kernel

private theorem ok_root_4_3_11_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.r.l T5_11.l.r suffix8288 = some suffix8289 := by decide +kernel

private theorem ok_root_4_3_11_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.r.r T5_11.l.l suffix8289 = some suffix8290 := by decide +kernel

private theorem ok_root_4_3_11_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.r.r T5_11.l.r suffix8290 = some suffix8291 := by decide +kernel

private theorem ok_root_4_3_11_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.r.l T4_3.r.l T5_11.l.l suffix8291 = some suffix8324 := by decide +kernel

private theorem ok_root_4_3_11_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.r.l T4_3.r.l T5_11.l.r suffix8324 = some suffix8356 := by decide +kernel

private theorem ok_root_4_3_11_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.r.l T4_3.r.r T5_11.l.l suffix8356 = some suffix8389 := by decide +kernel

private theorem ok_root_4_3_11_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.r.l T4_3.r.r T5_11.l.r suffix8389 = some suffix8390 := by decide +kernel

private theorem ok_root_4_3_11_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.r.r T4_3.r.l T5_11.l.l suffix8390 = some suffix8391 := by decide +kernel

private theorem ok_root_4_3_11_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.r.r T4_3.r.l T5_11.l.r suffix8391 = some suffix8392 := by decide +kernel

private theorem ok_root_4_3_11_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.r.r T4_3.r.r T5_11.l.l suffix8392 = some suffix8393 := by decide +kernel

private theorem ok_root_4_3_11_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.r.r T4_3.r.r T5_11.l.r suffix8393 = some suffix8394 := by decide +kernel

private theorem ok_root_4_3_11_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.r.l T4_3.r.l T5_11.l.l suffix8394 = some suffix8427 := by decide +kernel

private theorem ok_root_4_3_11_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.r.l T4_3.r.l T5_11.l.r suffix8427 = some suffix8459 := by decide +kernel

private theorem ok_root_4_3_11_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.r.l T4_3.r.r T5_11.l.l suffix8459 = some suffix8492 := by decide +kernel

private theorem ok_root_4_3_11_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.r.l T4_3.r.r T5_11.l.r suffix8492 = some suffix8525 := by decide +kernel

private theorem ok_root_4_3_11_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.r.r T4_3.r.l T5_11.l.l suffix8525 = some suffix8526 := by decide +kernel

private theorem ok_root_4_3_11_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.r.r T4_3.r.l T5_11.l.r suffix8526 = some suffix8527 := by decide +kernel

private theorem ok_root_4_3_11_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.r.r T4_3.r.r T5_11.l.l suffix8527 = some suffix8528 := by decide +kernel

private theorem ok_root_4_3_11_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.r.r T4_3.r.r T5_11.l.r suffix8528 = some suffix8529 := by decide +kernel

private theorem ok_root_4_3_11_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.r.l T4_3.r.l T5_11.l.l suffix8529 = some suffix8562 := by decide +kernel

private theorem ok_root_4_3_11_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.r.l T4_3.r.l T5_11.l.r suffix8562 = some suffix8563 := by decide +kernel

private theorem ok_root_4_3_11_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.r.l T4_3.r.r T5_11.l.l suffix8563 = some suffix8596 := by decide +kernel

private theorem ok_root_4_3_11_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.r.l T4_3.r.r T5_11.l.r suffix8596 = some suffix8597 := by decide +kernel

private theorem ok_root_4_3_11_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.r.r T4_3.r.l T5_11.l.l suffix8597 = some suffix8598 := by decide +kernel

private theorem ok_root_4_3_11_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.r.r T4_3.r.l T5_11.l.r suffix8598 = some suffix8599 := by decide +kernel

private theorem ok_root_4_3_11_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.r.r T4_3.r.r T5_11.l.l suffix8599 = some suffix8600 := by decide +kernel

private theorem ok_root_4_3_11_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.r.r T4_3.r.r T5_11.l.r suffix8600 = some suffix8601 := by decide +kernel

private theorem ok_root_4_3_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_1.r T3_4.r T4_3.r T5_11.l suffix8163 = some suffix8601 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_4.r T4_3.r T5_11.l suffix8164 = some suffix8601
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8394)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8291)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8287)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8197)
            · exact ok_root_4_3_11_b14_b0
            · exact ok_root_4_3_11_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8263)
            · exact ok_root_4_3_11_b14_b2
            · exact ok_root_4_3_11_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8288)
            · exact ok_root_4_3_11_b14_b4
            · exact ok_root_4_3_11_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8290)
            · exact ok_root_4_3_11_b14_b6
            · exact ok_root_4_3_11_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8324)
            · exact ok_root_4_3_11_b14_b8
            · exact ok_root_4_3_11_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8389)
            · exact ok_root_4_3_11_b14_b10
            · exact ok_root_4_3_11_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8391)
            · exact ok_root_4_3_11_b14_b12
            · exact ok_root_4_3_11_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8393)
            · exact ok_root_4_3_11_b14_b14
            · exact ok_root_4_3_11_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8529)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8525)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8427)
            · exact ok_root_4_3_11_b14_b16
            · exact ok_root_4_3_11_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8492)
            · exact ok_root_4_3_11_b14_b18
            · exact ok_root_4_3_11_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8526)
            · exact ok_root_4_3_11_b14_b20
            · exact ok_root_4_3_11_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8528)
            · exact ok_root_4_3_11_b14_b22
            · exact ok_root_4_3_11_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8563)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8562)
            · exact ok_root_4_3_11_b14_b24
            · exact ok_root_4_3_11_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8596)
            · exact ok_root_4_3_11_b14_b26
            · exact ok_root_4_3_11_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8598)
            · exact ok_root_4_3_11_b14_b28
            · exact ok_root_4_3_11_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8600)
            · exact ok_root_4_3_11_b14_b30
            · exact ok_root_4_3_11_b14_b31

private theorem ok_root_4_3_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_1.r T3_4.r T4_3.r T5_11.r suffix8601 = some suffix8618 := by decide +kernel

private theorem ok_root_4_3_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_1.l T3_4.l T4_3.l T5_11.l suffix8618 = some suffix8619 := by decide +kernel

private theorem ok_root_4_3_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_1.l T3_4.l T4_3.l T5_11.r suffix8619 = some suffix8619 := by decide +kernel

private theorem ok_root_4_3_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_1.l T3_4.l T4_3.r T5_11.l suffix8619 = some suffix8625 := by decide +kernel

private theorem ok_root_4_3_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_1.l T3_4.l T4_3.r T5_11.r suffix8625 = some suffix8626 := by decide +kernel

private theorem ok_root_4_3_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_1.l T3_4.r T4_3.l T5_11.l suffix8626 = some suffix8627 := by decide +kernel

private theorem ok_root_4_3_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_1.l T3_4.r T4_3.l T5_11.r suffix8627 = some suffix8627 := by decide +kernel

private theorem ok_root_4_3_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_1.l T3_4.r T4_3.r T5_11.l suffix8627 = some suffix8636 := by decide +kernel

private theorem ok_root_4_3_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_1.l T3_4.r T4_3.r T5_11.r suffix8636 = some suffix8637 := by decide +kernel

private theorem ok_root_4_3_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_1.r T3_4.l T4_3.l T5_11.l suffix8637 = some suffix8644 := by decide +kernel

private theorem ok_root_4_3_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_1.r T3_4.l T4_3.l T5_11.r suffix8644 = some suffix8644 := by decide +kernel

private theorem ok_root_4_3_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_1.r T3_4.l T4_3.r T5_11.l suffix8644 = some suffix8779 := by decide +kernel

private theorem ok_root_4_3_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_1.r T3_4.l T4_3.r T5_11.r suffix8779 = some suffix8780 := by decide +kernel

private theorem ok_root_4_3_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.r T2_1.r T3_4.r T4_3.l T5_11.l suffix8780 = some suffix8781 := by decide +kernel

private theorem ok_root_4_3_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.r T2_1.r T3_4.r T4_3.l T5_11.r suffix8781 = some suffix8782 := by decide +kernel

private theorem ok_root_4_3_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.r T2_1.r T3_4.r T4_3.r T5_11.l suffix8782 = some suffix8903 := by decide +kernel

private theorem ok_root_4_3_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.r T2_1.r T3_4.r T4_3.r T5_11.r suffix8903 = some suffix8904 := by decide +kernel

private theorem ok_root_4_3_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_4.v).add T4_3.v).add T5_11.v) T1_5 T2_1 T3_4 T4_3 T5_11 suffix7046 = some suffix8904 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_1 T3_4 T4_3 T5_11 suffix7047 = some suffix8904
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8618)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7419)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7226)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7115)
            · exact ok_root_4_3_11_b0
            · exact ok_root_4_3_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7225)
            · exact ok_root_4_3_11_b2
            · exact ok_root_4_3_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7275)
            · exact ok_root_4_3_11_b4
            · exact ok_root_4_3_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7412)
            · exact ok_root_4_3_11_b6
            · exact ok_root_4_3_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8036)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7599)
            · exact ok_root_4_3_11_b8
            · exact ok_root_4_3_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8029)
            · exact ok_root_4_3_11_b10
            · exact ok_root_4_3_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8162)
            · exact ok_root_4_3_11_b12
            · exact ok_root_4_3_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8601)
            · exact ok_root_4_3_11_b14
            · exact ok_root_4_3_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8637)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8619)
            · exact ok_root_4_3_11_b16
            · exact ok_root_4_3_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8625)
            · exact ok_root_4_3_11_b18
            · exact ok_root_4_3_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8627)
            · exact ok_root_4_3_11_b20
            · exact ok_root_4_3_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8636)
            · exact ok_root_4_3_11_b22
            · exact ok_root_4_3_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8780)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
            · exact ok_root_4_3_11_b24
            · exact ok_root_4_3_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8779)
            · exact ok_root_4_3_11_b26
            · exact ok_root_4_3_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8782)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8781)
            · exact ok_root_4_3_11_b28
            · exact ok_root_4_3_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8903)
            · exact ok_root_4_3_11_b30
            · exact ok_root_4_3_11_b31

private theorem ok_root_4_3 : run_root_4 T4_3 suffix2341 = some suffix8904 := by
  have h12 : allH [] run_root_4_3 suffix8904 = some suffix8904 := rfl
  have h11 := prepend (f := run_root_4_3) ok_root_4_3_11 h12
  have h10 := prepend (f := run_root_4_3) ok_root_4_3_10 h11
  have h9 := prepend (f := run_root_4_3) ok_root_4_3_9 h10
  have h8 := prepend (f := run_root_4_3) ok_root_4_3_8 h9
  have h7 := prepend (f := run_root_4_3) ok_root_4_3_7 h8
  have h6 := prepend (f := run_root_4_3) ok_root_4_3_6 h7
  have h5 := prepend (f := run_root_4_3) ok_root_4_3_5 h6
  have h4 := prepend (f := run_root_4_3) ok_root_4_3_4 h5
  have h3 := prepend (f := run_root_4_3) ok_root_4_3_3 h4
  have h2 := prepend (f := run_root_4_3) ok_root_4_3_2 h3
  have h1 := prepend (f := run_root_4_3) ok_root_4_3_1 h2
  have h0 := prepend (f := run_root_4_3) ok_root_4_3_0 h1
  exact h0

private noncomputable def run_root_4_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_4.v).add T4_4.v).add v.v) T1_5 T2_1 T3_4 T4_4 v

private theorem ok_root_4_4_0 : run_root_4_4 T5_0 suffix8904 = some suffix8908 := by decide +kernel

private theorem ok_root_4_4_1 : run_root_4_4 T5_1 suffix8908 = some suffix8909 := by decide +kernel

private theorem ok_root_4_4_2 : run_root_4_4 T5_2 suffix8909 = some suffix8909 := by decide +kernel

private theorem ok_root_4_4_3 : run_root_4_4 T5_3 suffix8909 = some suffix8909 := by decide +kernel

private theorem ok_root_4_4_4 : run_root_4_4 T5_4 suffix8909 = some suffix8909 := by decide +kernel

private theorem ok_root_4_4_5 : run_root_4_4 T5_5 suffix8909 = some suffix8909 := by decide +kernel

private theorem ok_root_4_4_6 : run_root_4_4 T5_6 suffix8909 = some suffix8909 := by decide +kernel

private theorem ok_root_4_4_7 : run_root_4_4 T5_7 suffix8909 = some suffix8909 := by decide +kernel

private theorem ok_root_4_4_8 : run_root_4_4 T5_8 suffix8909 = some suffix8909 := by decide +kernel

private theorem ok_root_4_4_9 : run_root_4_4 T5_9 suffix8909 = some suffix8910 := by decide +kernel

private theorem ok_root_4_4_10 : run_root_4_4 T5_10 suffix8910 = some suffix9012 := by decide +kernel

private theorem ok_root_4_4_11 : run_root_4_4 T5_11 suffix9012 = some suffix9198 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix8904 = some suffix9198 := by
  have h12 : allH [] run_root_4_4 suffix9198 = some suffix9198 := rfl
  have h11 := prepend (f := run_root_4_4) ok_root_4_4_11 h12
  have h10 := prepend (f := run_root_4_4) ok_root_4_4_10 h11
  have h9 := prepend (f := run_root_4_4) ok_root_4_4_9 h10
  have h8 := prepend (f := run_root_4_4) ok_root_4_4_8 h9
  have h7 := prepend (f := run_root_4_4) ok_root_4_4_7 h8
  have h6 := prepend (f := run_root_4_4) ok_root_4_4_6 h7
  have h5 := prepend (f := run_root_4_4) ok_root_4_4_5 h6
  have h4 := prepend (f := run_root_4_4) ok_root_4_4_4 h5
  have h3 := prepend (f := run_root_4_4) ok_root_4_4_3 h4
  have h2 := prepend (f := run_root_4_4) ok_root_4_4_2 h3
  have h1 := prepend (f := run_root_4_4) ok_root_4_4_1 h2
  have h0 := prepend (f := run_root_4_4) ok_root_4_4_0 h1
  exact h0

private theorem ok_root_4_5 : run_root_4 T4_5 suffix9198 = some suffix9203 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix9203 = some suffix9205 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix9205 = some suffix9205 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix9205 = some suffix9205 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix9205 = some suffix9206 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix9206 = some suffix9209 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix9209 = some suffix9211 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix2287 = some suffix9211 := by
  have h12 : allH [] run_root_4 suffix9211 = some suffix9211 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix9211 = some suffix9257 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix9257 = some suffix9259 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix9259 = some suffix9260 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix9260 = some suffix9270 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix9270 = some suffix9404 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix9404 = some suffix9507 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix9507 = some suffix9525 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_1.v) T1_5 T2_1 L3 L4 L5 suffix0 = some suffix9525 := by
  have h12 : allH [] run_root suffix9525 = some suffix9525 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_1 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_01

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_5_1 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_1 L3 L4 L5 hs_5_1 = true := by
  rw [Replay05_01.original]
  exact Replay05_01.checked
#print axioms sub2_5_1
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_5_1 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
