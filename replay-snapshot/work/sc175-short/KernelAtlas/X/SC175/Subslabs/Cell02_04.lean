import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell02_04
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_4.v).add v.v) T1_2 T2_4 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix11 = some suffix32 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_4.v).add T3_2.v).add v.v) T1_2 T2_4 T3_2 v L5

private noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_2.v).add T4_0.v).add v.v) T1_2 T2_4 T3_2 T4_0 v

private theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix32 = some suffix32 := by decide +kernel

private theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix32 = some suffix32 := by decide +kernel

private theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix32 = some suffix32 := by decide +kernel

private theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix32 = some suffix32 := by decide +kernel

private theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix32 = some suffix32 := by decide +kernel

private theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix32 = some suffix32 := by decide +kernel

private theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix32 = some suffix150 := by decide +kernel

private theorem ok_root_2_0_7 : run_root_2_0 T5_7 suffix150 = some suffix365 := by decide +kernel

private theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix365 = some suffix367 := by decide +kernel

private theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix367 = some suffix367 := by decide +kernel

private theorem ok_root_2_0_10 : run_root_2_0 T5_10 suffix367 = some suffix367 := by decide +kernel

private theorem ok_root_2_0_11 : run_root_2_0 T5_11 suffix367 = some suffix367 := by decide +kernel

private theorem ok_root_2_0 : run_root_2 T4_0 suffix32 = some suffix367 := by
  have h12 : allH [] run_root_2_0 suffix367 = some suffix367 := rfl
  have h11 := prepend (f := run_root_2_0) ok_root_2_0_11 h12
  have h10 := prepend (f := run_root_2_0) ok_root_2_0_10 h11
  have h9 := prepend (f := run_root_2_0) ok_root_2_0_9 h10
  have h8 := prepend (f := run_root_2_0) ok_root_2_0_8 h9
  have h7 := prepend (f := run_root_2_0) ok_root_2_0_7 h8
  have h6 := prepend (f := run_root_2_0) ok_root_2_0_6 h7
  have h5 := prepend (f := run_root_2_0) ok_root_2_0_5 h6
  have h4 := prepend (f := run_root_2_0) ok_root_2_0_4 h5
  have h3 := prepend (f := run_root_2_0) ok_root_2_0_3 h4
  have h2 := prepend (f := run_root_2_0) ok_root_2_0_2 h3
  have h1 := prepend (f := run_root_2_0) ok_root_2_0_1 h2
  have h0 := prepend (f := run_root_2_0) ok_root_2_0_0 h1
  exact h0

private theorem ok_root_2_1 : run_root_2 T4_1 suffix367 = some suffix369 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix369 = some suffix369 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix369 = some suffix369 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix369 = some suffix369 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix369 = some suffix371 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix371 = some suffix371 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix371 = some suffix371 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix371 = some suffix371 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix371 = some suffix373 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix373 = some suffix383 := by decide +kernel

private noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_2.v).add T4_11.v).add v.v) T1_2 T2_4 T3_2 T4_11 v

private theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix383 = some suffix383 := by decide +kernel

private theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix383 = some suffix383 := by decide +kernel

private theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix383 = some suffix383 := by decide +kernel

private theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix383 = some suffix383 := by decide +kernel

private theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix383 = some suffix383 := by decide +kernel

private theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix383 = some suffix387 := by decide +kernel

private theorem ok_root_2_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_2.l T4_11.l T5_6.l suffix388 = some suffix389 := by decide +kernel

private theorem ok_root_2_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_2.l T4_11.l T5_6.r suffix389 = some suffix390 := by decide +kernel

private theorem ok_root_2_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_2.l T4_11.r T5_6.l suffix390 = some suffix390 := by decide +kernel

private theorem ok_root_2_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_2.l T4_11.r T5_6.r suffix390 = some suffix391 := by decide +kernel

private theorem ok_root_2_11_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_2.r T4_11.l T5_6.l suffix391 = some suffix392 := by decide +kernel

private theorem ok_root_2_11_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_2.r T4_11.l T5_6.r suffix392 = some suffix393 := by decide +kernel

private theorem ok_root_2_11_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_2.r T4_11.r T5_6.l suffix393 = some suffix394 := by decide +kernel

private theorem ok_root_2_11_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_2.r T4_11.r T5_6.r suffix394 = some suffix395 := by decide +kernel

private theorem ok_root_2_11_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_2.l T4_11.l T5_6.l suffix395 = some suffix395 := by decide +kernel

private theorem ok_root_2_11_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_2.l T4_11.l T5_6.r suffix395 = some suffix395 := by decide +kernel

private theorem ok_root_2_11_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_2.l T4_11.r T5_6.l suffix395 = some suffix395 := by decide +kernel

private theorem ok_root_2_11_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_2.l T4_11.r T5_6.r suffix395 = some suffix395 := by decide +kernel

private theorem ok_root_2_11_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_2.r T4_11.l T5_6.l suffix395 = some suffix395 := by decide +kernel

private theorem ok_root_2_11_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_2.r T4_11.l T5_6.r suffix395 = some suffix395 := by decide +kernel

private theorem ok_root_2_11_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_2.r T4_11.r T5_6.l suffix395 = some suffix395 := by decide +kernel

private theorem ok_root_2_11_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_2.r T4_11.r T5_6.r suffix395 = some suffix395 := by decide +kernel

private theorem ok_root_2_11_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_2.l T4_11.l T5_6.l suffix395 = some suffix403 := by decide +kernel

private theorem ok_root_2_11_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_2.l T4_11.l T5_6.r suffix403 = some suffix416 := by decide +kernel

private theorem ok_root_2_11_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_2.l T4_11.r T5_6.l suffix416 = some suffix419 := by decide +kernel

private theorem ok_root_2_11_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_2.l T4_11.r T5_6.r suffix419 = some suffix432 := by decide +kernel

private theorem ok_root_2_11_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_2.r T4_11.l T5_6.l suffix432 = some suffix449 := by decide +kernel

private theorem ok_root_2_11_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_2.r T4_11.l T5_6.r suffix449 = some suffix564 := by decide +kernel

private theorem ok_root_2_11_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_2.r T4_11.r T5_6.l suffix564 = some suffix580 := by decide +kernel

private theorem ok_root_2_11_6_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.l suffix581 = some suffix582 := by decide +kernel

private theorem ok_root_2_11_6_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.r suffix582 = some suffix583 := by decide +kernel

private theorem ok_root_2_11_6_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.l suffix583 = some suffix584 := by decide +kernel

private theorem ok_root_2_11_6_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.r suffix584 = some suffix585 := by decide +kernel

private theorem ok_root_2_11_6_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.l suffix585 = some suffix586 := by decide +kernel

private theorem ok_root_2_11_6_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.r suffix586 = some suffix587 := by decide +kernel

private theorem ok_root_2_11_6_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.l suffix587 = some suffix588 := by decide +kernel

private theorem ok_root_2_11_6_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.r suffix588 = some suffix589 := by decide +kernel

private theorem ok_root_2_11_6_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.l suffix589 = some suffix590 := by decide +kernel

private theorem ok_root_2_11_6_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.r suffix590 = some suffix591 := by decide +kernel

private theorem ok_root_2_11_6_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.l suffix591 = some suffix591 := by decide +kernel

private theorem ok_root_2_11_6_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.r suffix591 = some suffix592 := by decide +kernel

private theorem ok_root_2_11_6_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.l suffix592 = some suffix593 := by decide +kernel

private theorem ok_root_2_11_6_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.r suffix593 = some suffix594 := by decide +kernel

private theorem ok_root_2_11_6_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.l suffix594 = some suffix595 := by decide +kernel

private theorem ok_root_2_11_6_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.r suffix595 = some suffix596 := by decide +kernel

private theorem ok_root_2_11_6_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.l suffix596 = some suffix629 := by decide +kernel

private theorem ok_root_2_11_6_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.r suffix629 = some suffix662 := by decide +kernel

private theorem ok_root_2_11_6_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.l suffix662 = some suffix693 := by decide +kernel

private theorem ok_root_2_11_6_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.r suffix693 = some suffix726 := by decide +kernel

private theorem ok_root_2_11_6_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.l suffix726 = some suffix759 := by decide +kernel

private theorem ok_root_2_11_6_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.r suffix759 = some suffix792 := by decide +kernel

private theorem ok_root_2_11_6_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.l suffix792 = some suffix825 := by decide +kernel

private theorem ok_root_2_11_6_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.r suffix825 = some suffix858 := by decide +kernel

private theorem ok_root_2_11_6_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.l suffix858 = some suffix859 := by decide +kernel

private theorem ok_root_2_11_6_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.r suffix859 = some suffix860 := by decide +kernel

private theorem ok_root_2_11_6_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.l suffix860 = some suffix861 := by decide +kernel

private theorem ok_root_2_11_6_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.r suffix861 = some suffix862 := by decide +kernel

private theorem ok_root_2_11_6_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.l suffix862 = some suffix863 := by decide +kernel

private theorem ok_root_2_11_6_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.r suffix863 = some suffix892 := by decide +kernel

private theorem ok_root_2_11_6_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.l suffix892 = some suffix893 := by decide +kernel

private theorem ok_root_2_11_6_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.r suffix893 = some suffix926 := by decide +kernel

private theorem ok_root_2_11_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_2.r T4_11.r T5_6.r suffix580 = some suffix926 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_4.l T3_2.r T4_11.r T5_6.r suffix581 = some suffix926
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix585)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix582)
            · exact ok_root_2_11_6_b23_b0
            · exact ok_root_2_11_6_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
            · exact ok_root_2_11_6_b23_b2
            · exact ok_root_2_11_6_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
            · exact ok_root_2_11_6_b23_b4
            · exact ok_root_2_11_6_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
            · exact ok_root_2_11_6_b23_b6
            · exact ok_root_2_11_6_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
            · exact ok_root_2_11_6_b23_b8
            · exact ok_root_2_11_6_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_11_6_b23_b10
            · exact ok_root_2_11_6_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
            · exact ok_root_2_11_6_b23_b12
            · exact ok_root_2_11_6_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
            · exact ok_root_2_11_6_b23_b14
            · exact ok_root_2_11_6_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix858)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix726)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
            · exact ok_root_2_11_6_b23_b16
            · exact ok_root_2_11_6_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_2_11_6_b23_b18
            · exact ok_root_2_11_6_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix759)
            · exact ok_root_2_11_6_b23_b20
            · exact ok_root_2_11_6_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix825)
            · exact ok_root_2_11_6_b23_b22
            · exact ok_root_2_11_6_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix862)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix859)
            · exact ok_root_2_11_6_b23_b24
            · exact ok_root_2_11_6_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix861)
            · exact ok_root_2_11_6_b23_b26
            · exact ok_root_2_11_6_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix863)
            · exact ok_root_2_11_6_b23_b28
            · exact ok_root_2_11_6_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
            · exact ok_root_2_11_6_b23_b30
            · exact ok_root_2_11_6_b23_b31

private theorem ok_root_2_11_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_2.l T4_11.l T5_6.l suffix926 = some suffix926 := by decide +kernel

private theorem ok_root_2_11_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_2.l T4_11.l T5_6.r suffix926 = some suffix927 := by decide +kernel

private theorem ok_root_2_11_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_2.l T4_11.r T5_6.l suffix927 = some suffix927 := by decide +kernel

private theorem ok_root_2_11_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_2.l T4_11.r T5_6.r suffix927 = some suffix927 := by decide +kernel

private theorem ok_root_2_11_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_2.r T4_11.l T5_6.l suffix927 = some suffix928 := by decide +kernel

private theorem ok_root_2_11_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_2.r T4_11.l T5_6.r suffix928 = some suffix929 := by decide +kernel

private theorem ok_root_2_11_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_2.r T4_11.r T5_6.l suffix929 = some suffix930 := by decide +kernel

private theorem ok_root_2_11_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_2.r T4_11.r T5_6.r suffix930 = some suffix935 := by decide +kernel

private theorem ok_root_2_11_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_2.v).add T4_11.v).add T5_6.v) T1_2 T2_4 T3_2 T4_11 T5_6 suffix387 = some suffix935 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_4 T3_2 T4_11 T5_6 suffix388 = some suffix935
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix389)
            · exact ok_root_2_11_6_b0
            · exact ok_root_2_11_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix390)
            · exact ok_root_2_11_6_b2
            · exact ok_root_2_11_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix392)
            · exact ok_root_2_11_6_b4
            · exact ok_root_2_11_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix394)
            · exact ok_root_2_11_6_b6
            · exact ok_root_2_11_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
            · exact ok_root_2_11_6_b8
            · exact ok_root_2_11_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
            · exact ok_root_2_11_6_b10
            · exact ok_root_2_11_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
            · exact ok_root_2_11_6_b12
            · exact ok_root_2_11_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
            · exact ok_root_2_11_6_b14
            · exact ok_root_2_11_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
            · exact ok_root_2_11_6_b16
            · exact ok_root_2_11_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix419)
            · exact ok_root_2_11_6_b18
            · exact ok_root_2_11_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix449)
            · exact ok_root_2_11_6_b20
            · exact ok_root_2_11_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix580)
            · exact ok_root_2_11_6_b22
            · exact ok_root_2_11_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_2_11_6_b24
            · exact ok_root_2_11_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
            · exact ok_root_2_11_6_b26
            · exact ok_root_2_11_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix928)
            · exact ok_root_2_11_6_b28
            · exact ok_root_2_11_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
            · exact ok_root_2_11_6_b30
            · exact ok_root_2_11_6_b31

private theorem ok_root_2_11_7 : run_root_2_11 T5_7 suffix935 = some suffix1086 := by decide +kernel

private theorem ok_root_2_11_8 : run_root_2_11 T5_8 suffix1086 = some suffix1087 := by decide +kernel

private theorem ok_root_2_11_9 : run_root_2_11 T5_9 suffix1087 = some suffix1087 := by decide +kernel

private theorem ok_root_2_11_10 : run_root_2_11 T5_10 suffix1087 = some suffix1087 := by decide +kernel

private theorem ok_root_2_11_11 : run_root_2_11 T5_11 suffix1087 = some suffix1087 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix383 = some suffix1087 := by
  have h12 : allH [] run_root_2_11 suffix1087 = some suffix1087 := rfl
  have h11 := prepend (f := run_root_2_11) ok_root_2_11_11 h12
  have h10 := prepend (f := run_root_2_11) ok_root_2_11_10 h11
  have h9 := prepend (f := run_root_2_11) ok_root_2_11_9 h10
  have h8 := prepend (f := run_root_2_11) ok_root_2_11_8 h9
  have h7 := prepend (f := run_root_2_11) ok_root_2_11_7 h8
  have h6 := prepend (f := run_root_2_11) ok_root_2_11_6 h7
  have h5 := prepend (f := run_root_2_11) ok_root_2_11_5 h6
  have h4 := prepend (f := run_root_2_11) ok_root_2_11_4 h5
  have h3 := prepend (f := run_root_2_11) ok_root_2_11_3 h4
  have h2 := prepend (f := run_root_2_11) ok_root_2_11_2 h3
  have h1 := prepend (f := run_root_2_11) ok_root_2_11_1 h2
  have h0 := prepend (f := run_root_2_11) ok_root_2_11_0 h1
  exact h0

private theorem ok_root_2 : run_root T3_2 suffix32 = some suffix1087 := by
  have h12 : allH [] run_root_2 suffix1087 = some suffix1087 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_4.v).add T3_3.v).add v.v) T1_2 T2_4 T3_3 v L5

private noncomputable def run_root_3_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_3.v).add T4_0.v).add v.v) T1_2 T2_4 T3_3 T4_0 v

private theorem ok_root_3_0_0 : run_root_3_0 T5_0 suffix1087 = some suffix1087 := by decide +kernel

private theorem ok_root_3_0_1 : run_root_3_0 T5_1 suffix1087 = some suffix1087 := by decide +kernel

private theorem ok_root_3_0_2 : run_root_3_0 T5_2 suffix1087 = some suffix1087 := by decide +kernel

private theorem ok_root_3_0_3 : run_root_3_0 T5_3 suffix1087 = some suffix1087 := by decide +kernel

private theorem ok_root_3_0_4 : run_root_3_0 T5_4 suffix1087 = some suffix1087 := by decide +kernel

private theorem ok_root_3_0_5 : run_root_3_0 T5_5 suffix1087 = some suffix1088 := by decide +kernel

private theorem ok_root_3_0_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.l T4_0.l T5_6.l suffix1089 = some suffix1090 := by decide +kernel

private theorem ok_root_3_0_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.l T4_0.l T5_6.r suffix1090 = some suffix1091 := by decide +kernel

private theorem ok_root_3_0_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.l T4_0.r T5_6.l suffix1091 = some suffix1091 := by decide +kernel

private theorem ok_root_3_0_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.l T4_0.r T5_6.r suffix1091 = some suffix1092 := by decide +kernel

private theorem ok_root_3_0_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.r T4_0.l T5_6.l suffix1092 = some suffix1092 := by decide +kernel

private theorem ok_root_3_0_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.r T4_0.l T5_6.r suffix1092 = some suffix1093 := by decide +kernel

private theorem ok_root_3_0_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.r T4_0.r T5_6.l suffix1093 = some suffix1093 := by decide +kernel

private theorem ok_root_3_0_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.r T4_0.r T5_6.r suffix1093 = some suffix1094 := by decide +kernel

private theorem ok_root_3_0_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.l T4_0.l T5_6.l suffix1094 = some suffix1094 := by decide +kernel

private theorem ok_root_3_0_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.l T4_0.l T5_6.r suffix1094 = some suffix1094 := by decide +kernel

private theorem ok_root_3_0_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.l T4_0.r T5_6.l suffix1094 = some suffix1094 := by decide +kernel

private theorem ok_root_3_0_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.l T4_0.r T5_6.r suffix1094 = some suffix1094 := by decide +kernel

private theorem ok_root_3_0_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.r T4_0.l T5_6.l suffix1094 = some suffix1094 := by decide +kernel

private theorem ok_root_3_0_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.r T4_0.l T5_6.r suffix1094 = some suffix1094 := by decide +kernel

private theorem ok_root_3_0_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.r T4_0.r T5_6.l suffix1094 = some suffix1094 := by decide +kernel

private theorem ok_root_3_0_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.r T4_0.r T5_6.r suffix1094 = some suffix1094 := by decide +kernel

private theorem ok_root_3_0_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.l T4_0.l T5_6.l suffix1094 = some suffix1095 := by decide +kernel

private theorem ok_root_3_0_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.l suffix1096 = some suffix1097 := by decide +kernel

private theorem ok_root_3_0_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.r suffix1097 = some suffix1130 := by decide +kernel

private theorem ok_root_3_0_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.l suffix1130 = some suffix1131 := by decide +kernel

private theorem ok_root_3_0_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.r suffix1131 = some suffix1132 := by decide +kernel

private theorem ok_root_3_0_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.l suffix1132 = some suffix1133 := by decide +kernel

private theorem ok_root_3_0_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.r suffix1133 = some suffix1134 := by decide +kernel

private theorem ok_root_3_0_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.l suffix1134 = some suffix1135 := by decide +kernel

private theorem ok_root_3_0_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.r suffix1135 = some suffix1136 := by decide +kernel

private theorem ok_root_3_0_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.l suffix1136 = some suffix1137 := by decide +kernel

private theorem ok_root_3_0_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.r suffix1137 = some suffix1138 := by decide +kernel

private theorem ok_root_3_0_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.l suffix1138 = some suffix1138 := by decide +kernel

private theorem ok_root_3_0_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.r suffix1138 = some suffix1139 := by decide +kernel

private theorem ok_root_3_0_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.l suffix1139 = some suffix1140 := by decide +kernel

private theorem ok_root_3_0_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.r suffix1140 = some suffix1141 := by decide +kernel

private theorem ok_root_3_0_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.l suffix1141 = some suffix1142 := by decide +kernel

private theorem ok_root_3_0_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.r suffix1142 = some suffix1143 := by decide +kernel

private theorem ok_root_3_0_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.l suffix1143 = some suffix1176 := by decide +kernel

private theorem ok_root_3_0_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.r suffix1176 = some suffix1209 := by decide +kernel

private theorem ok_root_3_0_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.l suffix1209 = some suffix1210 := by decide +kernel

private theorem ok_root_3_0_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.r suffix1210 = some suffix1243 := by decide +kernel

private theorem ok_root_3_0_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.l suffix1243 = some suffix1244 := by decide +kernel

private theorem ok_root_3_0_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.r suffix1244 = some suffix1277 := by decide +kernel

private theorem ok_root_3_0_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.l suffix1277 = some suffix1278 := by decide +kernel

private theorem ok_root_3_0_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.r suffix1278 = some suffix1311 := by decide +kernel

private theorem ok_root_3_0_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.l suffix1311 = some suffix1312 := by decide +kernel

private theorem ok_root_3_0_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.r suffix1312 = some suffix1345 := by decide +kernel

private theorem ok_root_3_0_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.l suffix1345 = some suffix1346 := by decide +kernel

private theorem ok_root_3_0_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.r suffix1346 = some suffix1375 := by decide +kernel

private theorem ok_root_3_0_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.l suffix1375 = some suffix1376 := by decide +kernel

private theorem ok_root_3_0_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.r suffix1376 = some suffix1409 := by decide +kernel

private theorem ok_root_3_0_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.l suffix1409 = some suffix1410 := by decide +kernel

private theorem ok_root_3_0_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.r suffix1410 = some suffix1443 := by decide +kernel

private theorem ok_root_3_0_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.l T4_0.l T5_6.r suffix1095 = some suffix1443 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_4.l T3_3.l T4_0.l T5_6.r suffix1096 = some suffix1443
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1136)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
            · exact ok_root_3_0_6_b17_b0
            · exact ok_root_3_0_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
            · exact ok_root_3_0_6_b17_b2
            · exact ok_root_3_0_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
            · exact ok_root_3_0_6_b17_b4
            · exact ok_root_3_0_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
            · exact ok_root_3_0_6_b17_b6
            · exact ok_root_3_0_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
            · exact ok_root_3_0_6_b17_b8
            · exact ok_root_3_0_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_3_0_6_b17_b10
            · exact ok_root_3_0_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
            · exact ok_root_3_0_6_b17_b12
            · exact ok_root_3_0_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_3_0_6_b17_b14
            · exact ok_root_3_0_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1176)
            · exact ok_root_3_0_6_b17_b16
            · exact ok_root_3_0_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
            · exact ok_root_3_0_6_b17_b18
            · exact ok_root_3_0_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
            · exact ok_root_3_0_6_b17_b20
            · exact ok_root_3_0_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1278)
            · exact ok_root_3_0_6_b17_b22
            · exact ok_root_3_0_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
            · exact ok_root_3_0_6_b17_b24
            · exact ok_root_3_0_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1346)
            · exact ok_root_3_0_6_b17_b26
            · exact ok_root_3_0_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
            · exact ok_root_3_0_6_b17_b28
            · exact ok_root_3_0_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1410)
            · exact ok_root_3_0_6_b17_b30
            · exact ok_root_3_0_6_b17_b31

private theorem ok_root_3_0_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.l T4_0.r T5_6.l suffix1443 = some suffix1443 := by decide +kernel

private theorem ok_root_3_0_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.l T4_0.r T5_6.r suffix1443 = some suffix1480 := by decide +kernel

private theorem ok_root_3_0_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.r T4_0.l T5_6.l suffix1480 = some suffix1481 := by decide +kernel

private theorem ok_root_3_0_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.r T4_0.l T5_6.r suffix1481 = some suffix1588 := by decide +kernel

private theorem ok_root_3_0_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.r T4_0.r T5_6.l suffix1588 = some suffix1588 := by decide +kernel

private theorem ok_root_3_0_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.r T4_0.r T5_6.r suffix1588 = some suffix1619 := by decide +kernel

private theorem ok_root_3_0_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.l T4_0.l T5_6.l suffix1619 = some suffix1620 := by decide +kernel

private theorem ok_root_3_0_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.l T4_0.l T5_6.r suffix1620 = some suffix1633 := by decide +kernel

private theorem ok_root_3_0_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.l T4_0.r T5_6.l suffix1633 = some suffix1633 := by decide +kernel

private theorem ok_root_3_0_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.l T4_0.r T5_6.r suffix1633 = some suffix1635 := by decide +kernel

private theorem ok_root_3_0_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.r T4_0.l T5_6.l suffix1635 = some suffix1636 := by decide +kernel

private theorem ok_root_3_0_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.r T4_0.l T5_6.r suffix1636 = some suffix1658 := by decide +kernel

private theorem ok_root_3_0_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.r T4_0.r T5_6.l suffix1658 = some suffix1658 := by decide +kernel

private theorem ok_root_3_0_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.r T4_0.r T5_6.r suffix1658 = some suffix1661 := by decide +kernel

private theorem ok_root_3_0_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_3.v).add T4_0.v).add T5_6.v) T1_2 T2_4 T3_3 T4_0 T5_6 suffix1088 = some suffix1661 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_4 T3_3 T4_0 T5_6 suffix1089 = some suffix1661
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
            · exact ok_root_3_0_6_b0
            · exact ok_root_3_0_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
            · exact ok_root_3_0_6_b2
            · exact ok_root_3_0_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
            · exact ok_root_3_0_6_b4
            · exact ok_root_3_0_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
            · exact ok_root_3_0_6_b6
            · exact ok_root_3_0_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_3_0_6_b8
            · exact ok_root_3_0_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_3_0_6_b10
            · exact ok_root_3_0_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_3_0_6_b12
            · exact ok_root_3_0_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_3_0_6_b14
            · exact ok_root_3_0_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1480)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1095)
            · exact ok_root_3_0_6_b16
            · exact ok_root_3_0_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
            · exact ok_root_3_0_6_b18
            · exact ok_root_3_0_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1481)
            · exact ok_root_3_0_6_b20
            · exact ok_root_3_0_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1588)
            · exact ok_root_3_0_6_b22
            · exact ok_root_3_0_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1635)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
            · exact ok_root_3_0_6_b24
            · exact ok_root_3_0_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
            · exact ok_root_3_0_6_b26
            · exact ok_root_3_0_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1636)
            · exact ok_root_3_0_6_b28
            · exact ok_root_3_0_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1658)
            · exact ok_root_3_0_6_b30
            · exact ok_root_3_0_6_b31

private theorem ok_root_3_0_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_4.l T3_3.l T4_0.l T5_7.l suffix1662 = some suffix1663 := by decide +kernel

private theorem ok_root_3_0_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_4.l T3_3.l T4_0.l T5_7.r suffix1663 = some suffix1664 := by decide +kernel

private theorem ok_root_3_0_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_4.l T3_3.l T4_0.r T5_7.l suffix1664 = some suffix1665 := by decide +kernel

private theorem ok_root_3_0_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_4.l T3_3.l T4_0.r T5_7.r suffix1665 = some suffix1666 := by decide +kernel

private theorem ok_root_3_0_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_4.l T3_3.r T4_0.l T5_7.l suffix1666 = some suffix1667 := by decide +kernel

private theorem ok_root_3_0_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_4.l T3_3.r T4_0.l T5_7.r suffix1667 = some suffix1668 := by decide +kernel

private theorem ok_root_3_0_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_4.l T3_3.r T4_0.r T5_7.l suffix1668 = some suffix1669 := by decide +kernel

private theorem ok_root_3_0_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_4.l T3_3.r T4_0.r T5_7.r suffix1669 = some suffix1670 := by decide +kernel

private theorem ok_root_3_0_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_4.r T3_3.l T4_0.l T5_7.l suffix1670 = some suffix1671 := by decide +kernel

private theorem ok_root_3_0_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_4.r T3_3.l T4_0.l T5_7.r suffix1671 = some suffix1671 := by decide +kernel

private theorem ok_root_3_0_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_4.r T3_3.l T4_0.r T5_7.l suffix1671 = some suffix1671 := by decide +kernel

private theorem ok_root_3_0_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_4.r T3_3.l T4_0.r T5_7.r suffix1671 = some suffix1671 := by decide +kernel

private theorem ok_root_3_0_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_4.r T3_3.r T4_0.l T5_7.l suffix1671 = some suffix1671 := by decide +kernel

private theorem ok_root_3_0_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_4.r T3_3.r T4_0.l T5_7.r suffix1671 = some suffix1671 := by decide +kernel

private theorem ok_root_3_0_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_4.r T3_3.r T4_0.r T5_7.l suffix1671 = some suffix1672 := by decide +kernel

private theorem ok_root_3_0_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_4.r T3_3.r T4_0.r T5_7.r suffix1672 = some suffix1673 := by decide +kernel

private theorem ok_root_3_0_7_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.l suffix1674 = some suffix1707 := by decide +kernel

private theorem ok_root_3_0_7_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.r suffix1707 = some suffix1738 := by decide +kernel

private theorem ok_root_3_0_7_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.l suffix1738 = some suffix1771 := by decide +kernel

private theorem ok_root_3_0_7_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.r suffix1771 = some suffix1802 := by decide +kernel

private theorem ok_root_3_0_7_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.l suffix1802 = some suffix1835 := by decide +kernel

private theorem ok_root_3_0_7_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.r suffix1835 = some suffix1836 := by decide +kernel

private theorem ok_root_3_0_7_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.l suffix1836 = some suffix1869 := by decide +kernel

private theorem ok_root_3_0_7_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.r suffix1869 = some suffix1902 := by decide +kernel

private theorem ok_root_3_0_7_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.l suffix1902 = some suffix1903 := by decide +kernel

private theorem ok_root_3_0_7_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.r suffix1903 = some suffix1904 := by decide +kernel

private theorem ok_root_3_0_7_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.l suffix1904 = some suffix1905 := by decide +kernel

private theorem ok_root_3_0_7_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.r suffix1905 = some suffix1906 := by decide +kernel

private theorem ok_root_3_0_7_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.l suffix1906 = some suffix1907 := by decide +kernel

private theorem ok_root_3_0_7_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.r suffix1907 = some suffix1908 := by decide +kernel

private theorem ok_root_3_0_7_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.l suffix1908 = some suffix1909 := by decide +kernel

private theorem ok_root_3_0_7_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.r suffix1909 = some suffix1910 := by decide +kernel

private theorem ok_root_3_0_7_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.l suffix1910 = some suffix1943 := by decide +kernel

private theorem ok_root_3_0_7_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.r suffix1943 = some suffix1976 := by decide +kernel

private theorem ok_root_3_0_7_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.l suffix1976 = some suffix2009 := by decide +kernel

private theorem ok_root_3_0_7_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.r suffix2009 = some suffix2042 := by decide +kernel

private theorem ok_root_3_0_7_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.l suffix2042 = some suffix2075 := by decide +kernel

private theorem ok_root_3_0_7_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.r suffix2075 = some suffix2108 := by decide +kernel

private theorem ok_root_3_0_7_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.l suffix2108 = some suffix2141 := by decide +kernel

private theorem ok_root_3_0_7_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.r suffix2141 = some suffix2174 := by decide +kernel

private theorem ok_root_3_0_7_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.l suffix2174 = some suffix2207 := by decide +kernel

private theorem ok_root_3_0_7_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.r suffix2207 = some suffix2208 := by decide +kernel

private theorem ok_root_3_0_7_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.l suffix2208 = some suffix2241 := by decide +kernel

private theorem ok_root_3_0_7_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.r suffix2241 = some suffix2274 := by decide +kernel

private theorem ok_root_3_0_7_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.l suffix2274 = some suffix2307 := by decide +kernel

private theorem ok_root_3_0_7_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.r suffix2307 = some suffix2339 := by decide +kernel

private theorem ok_root_3_0_7_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.l suffix2339 = some suffix2372 := by decide +kernel

private theorem ok_root_3_0_7_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.r suffix2372 = some suffix2405 := by decide +kernel

private theorem ok_root_3_0_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_4.l T3_3.l T4_0.l T5_7.l suffix1673 = some suffix2405 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_4.l T3_3.l T4_0.l T5_7.l suffix1674 = some suffix2405
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1910)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1802)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1707)
            · exact ok_root_3_0_7_b16_b0
            · exact ok_root_3_0_7_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
            · exact ok_root_3_0_7_b16_b2
            · exact ok_root_3_0_7_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_3_0_7_b16_b4
            · exact ok_root_3_0_7_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
            · exact ok_root_3_0_7_b16_b6
            · exact ok_root_3_0_7_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1903)
            · exact ok_root_3_0_7_b16_b8
            · exact ok_root_3_0_7_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
            · exact ok_root_3_0_7_b16_b10
            · exact ok_root_3_0_7_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1907)
            · exact ok_root_3_0_7_b16_b12
            · exact ok_root_3_0_7_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1909)
            · exact ok_root_3_0_7_b16_b14
            · exact ok_root_3_0_7_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2174)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1943)
            · exact ok_root_3_0_7_b16_b16
            · exact ok_root_3_0_7_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2009)
            · exact ok_root_3_0_7_b16_b18
            · exact ok_root_3_0_7_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2075)
            · exact ok_root_3_0_7_b16_b20
            · exact ok_root_3_0_7_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2141)
            · exact ok_root_3_0_7_b16_b22
            · exact ok_root_3_0_7_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2274)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2207)
            · exact ok_root_3_0_7_b16_b24
            · exact ok_root_3_0_7_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2241)
            · exact ok_root_3_0_7_b16_b26
            · exact ok_root_3_0_7_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2307)
            · exact ok_root_3_0_7_b16_b28
            · exact ok_root_3_0_7_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2372)
            · exact ok_root_3_0_7_b16_b30
            · exact ok_root_3_0_7_b16_b31

private theorem ok_root_3_0_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_4.l T3_3.l T4_0.l T5_7.r suffix2405 = some suffix2493 := by decide +kernel

private theorem ok_root_3_0_7_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.r.l T5_7.l.l suffix2494 = some suffix2511 := by decide +kernel

private theorem ok_root_3_0_7_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.r.l T5_7.l.r suffix2511 = some suffix2530 := by decide +kernel

private theorem ok_root_3_0_7_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.r.r T5_7.l.l suffix2530 = some suffix2531 := by decide +kernel

private theorem ok_root_3_0_7_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.r.r T5_7.l.r suffix2531 = some suffix2532 := by decide +kernel

private theorem ok_root_3_0_7_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.r.l T5_7.l.l suffix2532 = some suffix2555 := by decide +kernel

private theorem ok_root_3_0_7_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.r.l T5_7.l.r suffix2555 = some suffix2583 := by decide +kernel

private theorem ok_root_3_0_7_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.r.r T5_7.l.l suffix2583 = some suffix2584 := by decide +kernel

private theorem ok_root_3_0_7_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.r.r T5_7.l.r suffix2584 = some suffix2585 := by decide +kernel

private theorem ok_root_3_0_7_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.r.l T5_7.l.l suffix2585 = some suffix2586 := by decide +kernel

private theorem ok_root_3_0_7_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.r.l T5_7.l.r suffix2586 = some suffix2587 := by decide +kernel

private theorem ok_root_3_0_7_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.r.r T5_7.l.l suffix2587 = some suffix2587 := by decide +kernel

private theorem ok_root_3_0_7_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.r.r T5_7.l.r suffix2587 = some suffix2587 := by decide +kernel

private theorem ok_root_3_0_7_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.r.l T5_7.l.l suffix2587 = some suffix2588 := by decide +kernel

private theorem ok_root_3_0_7_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.r.l T5_7.l.r suffix2588 = some suffix2589 := by decide +kernel

private theorem ok_root_3_0_7_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.r.r T5_7.l.l suffix2589 = some suffix2590 := by decide +kernel

private theorem ok_root_3_0_7_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.r.r T5_7.l.r suffix2590 = some suffix2591 := by decide +kernel

private theorem ok_root_3_0_7_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.r.l T5_7.l.l suffix2591 = some suffix2623 := by decide +kernel

private theorem ok_root_3_0_7_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.r.l T5_7.l.r suffix2623 = some suffix2656 := by decide +kernel

private theorem ok_root_3_0_7_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.r.r T5_7.l.l suffix2656 = some suffix2657 := by decide +kernel

private theorem ok_root_3_0_7_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.r.r T5_7.l.r suffix2657 = some suffix2664 := by decide +kernel

private theorem ok_root_3_0_7_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.r.l T5_7.l.l suffix2664 = some suffix2697 := by decide +kernel

private theorem ok_root_3_0_7_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.r.l T5_7.l.r suffix2697 = some suffix2730 := by decide +kernel

private theorem ok_root_3_0_7_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.r.r T5_7.l.l suffix2730 = some suffix2743 := by decide +kernel

private theorem ok_root_3_0_7_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.r.r T5_7.l.r suffix2743 = some suffix2763 := by decide +kernel

private theorem ok_root_3_0_7_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.r.l T5_7.l.l suffix2763 = some suffix2764 := by decide +kernel

private theorem ok_root_3_0_7_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.r.l T5_7.l.r suffix2764 = some suffix2787 := by decide +kernel

private theorem ok_root_3_0_7_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.r.r T5_7.l.l suffix2787 = some suffix2788 := by decide +kernel

private theorem ok_root_3_0_7_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.r.r T5_7.l.r suffix2788 = some suffix2789 := by decide +kernel

private theorem ok_root_3_0_7_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.r.l T5_7.l.l suffix2789 = some suffix2821 := by decide +kernel

private theorem ok_root_3_0_7_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.r.l T5_7.l.r suffix2821 = some suffix2854 := by decide +kernel

private theorem ok_root_3_0_7_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.r.r T5_7.l.l suffix2854 = some suffix2860 := by decide +kernel

private theorem ok_root_3_0_7_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.r.r T5_7.l.r suffix2860 = some suffix2877 := by decide +kernel

private theorem ok_root_3_0_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_4.l T3_3.l T4_0.r T5_7.l suffix2493 = some suffix2877 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_4.l T3_3.l T4_0.r T5_7.l suffix2494 = some suffix2877
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
            · exact ok_root_3_0_7_b18_b0
            · exact ok_root_3_0_7_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
            · exact ok_root_3_0_7_b18_b2
            · exact ok_root_3_0_7_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2555)
            · exact ok_root_3_0_7_b18_b4
            · exact ok_root_3_0_7_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2584)
            · exact ok_root_3_0_7_b18_b6
            · exact ok_root_3_0_7_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2587)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
            · exact ok_root_3_0_7_b18_b8
            · exact ok_root_3_0_7_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2587)
            · exact ok_root_3_0_7_b18_b10
            · exact ok_root_3_0_7_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2588)
            · exact ok_root_3_0_7_b18_b12
            · exact ok_root_3_0_7_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
            · exact ok_root_3_0_7_b18_b14
            · exact ok_root_3_0_7_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2664)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2623)
            · exact ok_root_3_0_7_b18_b16
            · exact ok_root_3_0_7_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2657)
            · exact ok_root_3_0_7_b18_b18
            · exact ok_root_3_0_7_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
            · exact ok_root_3_0_7_b18_b20
            · exact ok_root_3_0_7_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
            · exact ok_root_3_0_7_b18_b22
            · exact ok_root_3_0_7_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2764)
            · exact ok_root_3_0_7_b18_b24
            · exact ok_root_3_0_7_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2788)
            · exact ok_root_3_0_7_b18_b26
            · exact ok_root_3_0_7_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
            · exact ok_root_3_0_7_b18_b28
            · exact ok_root_3_0_7_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2860)
            · exact ok_root_3_0_7_b18_b30
            · exact ok_root_3_0_7_b18_b31

private theorem ok_root_3_0_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_4.l T3_3.l T4_0.r T5_7.r suffix2877 = some suffix2995 := by decide +kernel

private theorem ok_root_3_0_7_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.r.l T4_0.l.l T5_7.l.l suffix2996 = some suffix2997 := by decide +kernel

private theorem ok_root_3_0_7_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.r.l T4_0.l.l T5_7.l.r suffix2997 = some suffix2998 := by decide +kernel

private theorem ok_root_3_0_7_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.r.l T4_0.l.r T5_7.l.l suffix2998 = some suffix3019 := by decide +kernel

private theorem ok_root_3_0_7_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.r.l T4_0.l.r T5_7.l.r suffix3019 = some suffix3020 := by decide +kernel

private theorem ok_root_3_0_7_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.r.r T4_0.l.l T5_7.l.l suffix3020 = some suffix3021 := by decide +kernel

private theorem ok_root_3_0_7_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.r.r T4_0.l.l T5_7.l.r suffix3021 = some suffix3021 := by decide +kernel

private theorem ok_root_3_0_7_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.r.r T4_0.l.r T5_7.l.l suffix3021 = some suffix3022 := by decide +kernel

private theorem ok_root_3_0_7_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.r.r T4_0.l.r T5_7.l.r suffix3022 = some suffix3023 := by decide +kernel

private theorem ok_root_3_0_7_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.r.l T4_0.l.l T5_7.l.l suffix3023 = some suffix3024 := by decide +kernel

private theorem ok_root_3_0_7_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.r.l T4_0.l.l T5_7.l.r suffix3024 = some suffix3025 := by decide +kernel

private theorem ok_root_3_0_7_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.r.l T4_0.l.r T5_7.l.l suffix3025 = some suffix3026 := by decide +kernel

private theorem ok_root_3_0_7_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.r.l T4_0.l.r T5_7.l.r suffix3026 = some suffix3027 := by decide +kernel

private theorem ok_root_3_0_7_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.r.r T4_0.l.l T5_7.l.l suffix3027 = some suffix3027 := by decide +kernel

private theorem ok_root_3_0_7_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.r.r T4_0.l.l T5_7.l.r suffix3027 = some suffix3027 := by decide +kernel

private theorem ok_root_3_0_7_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.r.r T4_0.l.r T5_7.l.l suffix3027 = some suffix3028 := by decide +kernel

private theorem ok_root_3_0_7_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.r.r T4_0.l.r T5_7.l.r suffix3028 = some suffix3029 := by decide +kernel

private theorem ok_root_3_0_7_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.r.l T4_0.l.l T5_7.l.l suffix3029 = some suffix3062 := by decide +kernel

private theorem ok_root_3_0_7_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.r.l T4_0.l.l T5_7.l.r suffix3062 = some suffix3080 := by decide +kernel

private theorem ok_root_3_0_7_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.r.l T4_0.l.r T5_7.l.l suffix3080 = some suffix3113 := by decide +kernel

private theorem ok_root_3_0_7_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.r.l T4_0.l.r T5_7.l.r suffix3113 = some suffix3145 := by decide +kernel

private theorem ok_root_3_0_7_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.r.r T4_0.l.l T5_7.l.l suffix3145 = some suffix3146 := by decide +kernel

private theorem ok_root_3_0_7_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.r.r T4_0.l.l T5_7.l.r suffix3146 = some suffix3147 := by decide +kernel

private theorem ok_root_3_0_7_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.r.r T4_0.l.r T5_7.l.l suffix3147 = some suffix3148 := by decide +kernel

private theorem ok_root_3_0_7_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.r.r T4_0.l.r T5_7.l.r suffix3148 = some suffix3158 := by decide +kernel

private theorem ok_root_3_0_7_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.r.l T4_0.l.l T5_7.l.l suffix3158 = some suffix3189 := by decide +kernel

private theorem ok_root_3_0_7_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.r.l T4_0.l.l T5_7.l.r suffix3189 = some suffix3212 := by decide +kernel

private theorem ok_root_3_0_7_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.r.l T4_0.l.r T5_7.l.l suffix3212 = some suffix3245 := by decide +kernel

private theorem ok_root_3_0_7_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.r.l T4_0.l.r T5_7.l.r suffix3245 = some suffix3278 := by decide +kernel

private theorem ok_root_3_0_7_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.r.r T4_0.l.l T5_7.l.l suffix3278 = some suffix3279 := by decide +kernel

private theorem ok_root_3_0_7_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.r.r T4_0.l.l T5_7.l.r suffix3279 = some suffix3280 := by decide +kernel

private theorem ok_root_3_0_7_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.r.r T4_0.l.r T5_7.l.l suffix3280 = some suffix3297 := by decide +kernel

private theorem ok_root_3_0_7_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.r.r T4_0.l.r T5_7.l.r suffix3297 = some suffix3313 := by decide +kernel

private theorem ok_root_3_0_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_4.l T3_3.r T4_0.l T5_7.l suffix2995 = some suffix3313 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_4.l T3_3.r T4_0.l T5_7.l suffix2996 = some suffix3313
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3023)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2997)
            · exact ok_root_3_0_7_b20_b0
            · exact ok_root_3_0_7_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3019)
            · exact ok_root_3_0_7_b20_b2
            · exact ok_root_3_0_7_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3021)
            · exact ok_root_3_0_7_b20_b4
            · exact ok_root_3_0_7_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
            · exact ok_root_3_0_7_b20_b6
            · exact ok_root_3_0_7_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3024)
            · exact ok_root_3_0_7_b20_b8
            · exact ok_root_3_0_7_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
            · exact ok_root_3_0_7_b20_b10
            · exact ok_root_3_0_7_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
            · exact ok_root_3_0_7_b20_b12
            · exact ok_root_3_0_7_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_3_0_7_b20_b14
            · exact ok_root_3_0_7_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3062)
            · exact ok_root_3_0_7_b20_b16
            · exact ok_root_3_0_7_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3113)
            · exact ok_root_3_0_7_b20_b18
            · exact ok_root_3_0_7_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3146)
            · exact ok_root_3_0_7_b20_b20
            · exact ok_root_3_0_7_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
            · exact ok_root_3_0_7_b20_b22
            · exact ok_root_3_0_7_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3278)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3189)
            · exact ok_root_3_0_7_b20_b24
            · exact ok_root_3_0_7_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
            · exact ok_root_3_0_7_b20_b26
            · exact ok_root_3_0_7_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3279)
            · exact ok_root_3_0_7_b20_b28
            · exact ok_root_3_0_7_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3297)
            · exact ok_root_3_0_7_b20_b30
            · exact ok_root_3_0_7_b20_b31

private theorem ok_root_3_0_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_4.l T3_3.r T4_0.l T5_7.r suffix3313 = some suffix3335 := by decide +kernel

private theorem ok_root_3_0_7_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.r.l T4_0.r.l T5_7.l.l suffix3336 = some suffix3347 := by decide +kernel

private theorem ok_root_3_0_7_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.r.l T4_0.r.l T5_7.l.r suffix3347 = some suffix3367 := by decide +kernel

private theorem ok_root_3_0_7_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.r.l T4_0.r.r T5_7.l.l suffix3367 = some suffix3368 := by decide +kernel

private theorem ok_root_3_0_7_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.r.l T4_0.r.r T5_7.l.r suffix3368 = some suffix3369 := by decide +kernel

private theorem ok_root_3_0_7_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.r.r T4_0.r.l T5_7.l.l suffix3369 = some suffix3370 := by decide +kernel

private theorem ok_root_3_0_7_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.r.r T4_0.r.l T5_7.l.r suffix3370 = some suffix3371 := by decide +kernel

private theorem ok_root_3_0_7_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.l T3_3.r.r T4_0.r.r T5_7.l.l suffix3371 = some suffix3371 := by decide +kernel

private theorem ok_root_3_0_7_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.l T3_3.r.r T4_0.r.r T5_7.l.r suffix3371 = some suffix3372 := by decide +kernel

private theorem ok_root_3_0_7_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.r.l T4_0.r.l T5_7.l.l suffix3372 = some suffix3373 := by decide +kernel

private theorem ok_root_3_0_7_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.r.l T4_0.r.l T5_7.l.r suffix3373 = some suffix3374 := by decide +kernel

private theorem ok_root_3_0_7_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.r.l T4_0.r.r T5_7.l.l suffix3374 = some suffix3375 := by decide +kernel

private theorem ok_root_3_0_7_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.r.l T4_0.r.r T5_7.l.r suffix3375 = some suffix3376 := by decide +kernel

private theorem ok_root_3_0_7_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.r.r T4_0.r.l T5_7.l.l suffix3376 = some suffix3377 := by decide +kernel

private theorem ok_root_3_0_7_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.r.r T4_0.r.l T5_7.l.r suffix3377 = some suffix3378 := by decide +kernel

private theorem ok_root_3_0_7_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_4.l.r T3_3.r.r T4_0.r.r T5_7.l.l suffix3378 = some suffix3378 := by decide +kernel

private theorem ok_root_3_0_7_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_4.l.r T3_3.r.r T4_0.r.r T5_7.l.r suffix3378 = some suffix3379 := by decide +kernel

private theorem ok_root_3_0_7_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.r.l T4_0.r.l T5_7.l.l suffix3379 = some suffix3411 := by decide +kernel

private theorem ok_root_3_0_7_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.r.l T4_0.r.l T5_7.l.r suffix3411 = some suffix3444 := by decide +kernel

private theorem ok_root_3_0_7_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.r.l T4_0.r.r T5_7.l.l suffix3444 = some suffix3453 := by decide +kernel

private theorem ok_root_3_0_7_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.r.l T4_0.r.r T5_7.l.r suffix3453 = some suffix3475 := by decide +kernel

private theorem ok_root_3_0_7_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.r.r T4_0.r.l T5_7.l.l suffix3475 = some suffix3482 := by decide +kernel

private theorem ok_root_3_0_7_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.r.r T4_0.r.l T5_7.l.r suffix3482 = some suffix3497 := by decide +kernel

private theorem ok_root_3_0_7_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.l T3_3.r.r T4_0.r.r T5_7.l.l suffix3497 = some suffix3498 := by decide +kernel

private theorem ok_root_3_0_7_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.l T3_3.r.r T4_0.r.r T5_7.l.r suffix3498 = some suffix3499 := by decide +kernel

private theorem ok_root_3_0_7_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.r.l T4_0.r.l T5_7.l.l suffix3499 = some suffix3532 := by decide +kernel

private theorem ok_root_3_0_7_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.r.l T4_0.r.l T5_7.l.r suffix3532 = some suffix3565 := by decide +kernel

private theorem ok_root_3_0_7_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.r.l T4_0.r.r T5_7.l.l suffix3565 = some suffix3576 := by decide +kernel

private theorem ok_root_3_0_7_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.r.l T4_0.r.r T5_7.l.r suffix3576 = some suffix3601 := by decide +kernel

private theorem ok_root_3_0_7_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.r.r T4_0.r.l T5_7.l.l suffix3601 = some suffix3617 := by decide +kernel

private theorem ok_root_3_0_7_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.r.r T4_0.r.l T5_7.l.r suffix3617 = some suffix3642 := by decide +kernel

private theorem ok_root_3_0_7_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_4.l.r T3_3.r.r T4_0.r.r T5_7.l.l suffix3642 = some suffix3643 := by decide +kernel

private theorem ok_root_3_0_7_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_4.l.r T3_3.r.r T4_0.r.r T5_7.l.r suffix3643 = some suffix3644 := by decide +kernel

private theorem ok_root_3_0_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_4.l T3_3.r T4_0.r T5_7.l suffix3335 = some suffix3644 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_4.l T3_3.r T4_0.r T5_7.l suffix3336 = some suffix3644
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3379)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3372)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3369)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3347)
            · exact ok_root_3_0_7_b22_b0
            · exact ok_root_3_0_7_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3368)
            · exact ok_root_3_0_7_b22_b2
            · exact ok_root_3_0_7_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3370)
            · exact ok_root_3_0_7_b22_b4
            · exact ok_root_3_0_7_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3371)
            · exact ok_root_3_0_7_b22_b6
            · exact ok_root_3_0_7_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3376)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
            · exact ok_root_3_0_7_b22_b8
            · exact ok_root_3_0_7_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3375)
            · exact ok_root_3_0_7_b22_b10
            · exact ok_root_3_0_7_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3377)
            · exact ok_root_3_0_7_b22_b12
            · exact ok_root_3_0_7_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3378)
            · exact ok_root_3_0_7_b22_b14
            · exact ok_root_3_0_7_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3499)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3475)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3411)
            · exact ok_root_3_0_7_b22_b16
            · exact ok_root_3_0_7_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3453)
            · exact ok_root_3_0_7_b22_b18
            · exact ok_root_3_0_7_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3482)
            · exact ok_root_3_0_7_b22_b20
            · exact ok_root_3_0_7_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3498)
            · exact ok_root_3_0_7_b22_b22
            · exact ok_root_3_0_7_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3601)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3532)
            · exact ok_root_3_0_7_b22_b24
            · exact ok_root_3_0_7_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
            · exact ok_root_3_0_7_b22_b26
            · exact ok_root_3_0_7_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3617)
            · exact ok_root_3_0_7_b22_b28
            · exact ok_root_3_0_7_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3643)
            · exact ok_root_3_0_7_b22_b30
            · exact ok_root_3_0_7_b22_b31

private theorem ok_root_3_0_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_4.l T3_3.r T4_0.r T5_7.r suffix3644 = some suffix3766 := by decide +kernel

private theorem ok_root_3_0_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_4.r T3_3.l T4_0.l T5_7.l suffix3766 = some suffix3810 := by decide +kernel

private theorem ok_root_3_0_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_4.r T3_3.l T4_0.l T5_7.r suffix3810 = some suffix3811 := by decide +kernel

private theorem ok_root_3_0_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_4.r T3_3.l T4_0.r T5_7.l suffix3811 = some suffix3822 := by decide +kernel

private theorem ok_root_3_0_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_4.r T3_3.l T4_0.r T5_7.r suffix3822 = some suffix3823 := by decide +kernel

private theorem ok_root_3_0_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_4.r T3_3.r T4_0.l T5_7.l suffix3823 = some suffix3864 := by decide +kernel

private theorem ok_root_3_0_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_4.r T3_3.r T4_0.l T5_7.r suffix3864 = some suffix3868 := by decide +kernel

private theorem ok_root_3_0_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_4.r T3_3.r T4_0.r T5_7.l suffix3868 = some suffix3938 := by decide +kernel

private theorem ok_root_3_0_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_4.r T3_3.r T4_0.r T5_7.r suffix3938 = some suffix3951 := by decide +kernel

private theorem ok_root_3_0_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_3.v).add T4_0.v).add T5_7.v) T1_2 T2_4 T3_3 T4_0 T5_7 suffix1661 = some suffix3951 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_4 T3_3 T4_0 T5_7 suffix1662 = some suffix3951
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1663)
            · exact ok_root_3_0_7_b0
            · exact ok_root_3_0_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
            · exact ok_root_3_0_7_b2
            · exact ok_root_3_0_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
            · exact ok_root_3_0_7_b4
            · exact ok_root_3_0_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
            · exact ok_root_3_0_7_b6
            · exact ok_root_3_0_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_3_0_7_b8
            · exact ok_root_3_0_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_3_0_7_b10
            · exact ok_root_3_0_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_3_0_7_b12
            · exact ok_root_3_0_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
            · exact ok_root_3_0_7_b14
            · exact ok_root_3_0_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3766)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2995)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2405)
            · exact ok_root_3_0_7_b16
            · exact ok_root_3_0_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2877)
            · exact ok_root_3_0_7_b18
            · exact ok_root_3_0_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3313)
            · exact ok_root_3_0_7_b20
            · exact ok_root_3_0_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3644)
            · exact ok_root_3_0_7_b22
            · exact ok_root_3_0_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3823)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
            · exact ok_root_3_0_7_b24
            · exact ok_root_3_0_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3822)
            · exact ok_root_3_0_7_b26
            · exact ok_root_3_0_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3864)
            · exact ok_root_3_0_7_b28
            · exact ok_root_3_0_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
            · exact ok_root_3_0_7_b30
            · exact ok_root_3_0_7_b31

private theorem ok_root_3_0_8 : run_root_3_0 T5_8 suffix3951 = some suffix3958 := by decide +kernel

private theorem ok_root_3_0_9 : run_root_3_0 T5_9 suffix3958 = some suffix3958 := by decide +kernel

private theorem ok_root_3_0_10 : run_root_3_0 T5_10 suffix3958 = some suffix3958 := by decide +kernel

private theorem ok_root_3_0_11 : run_root_3_0 T5_11 suffix3958 = some suffix3958 := by decide +kernel

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1087 = some suffix3958 := by
  have h12 : allH [] run_root_3_0 suffix3958 = some suffix3958 := rfl
  have h11 := prepend (f := run_root_3_0) ok_root_3_0_11 h12
  have h10 := prepend (f := run_root_3_0) ok_root_3_0_10 h11
  have h9 := prepend (f := run_root_3_0) ok_root_3_0_9 h10
  have h8 := prepend (f := run_root_3_0) ok_root_3_0_8 h9
  have h7 := prepend (f := run_root_3_0) ok_root_3_0_7 h8
  have h6 := prepend (f := run_root_3_0) ok_root_3_0_6 h7
  have h5 := prepend (f := run_root_3_0) ok_root_3_0_5 h6
  have h4 := prepend (f := run_root_3_0) ok_root_3_0_4 h5
  have h3 := prepend (f := run_root_3_0) ok_root_3_0_3 h4
  have h2 := prepend (f := run_root_3_0) ok_root_3_0_2 h3
  have h1 := prepend (f := run_root_3_0) ok_root_3_0_1 h2
  have h0 := prepend (f := run_root_3_0) ok_root_3_0_0 h1
  exact h0

private theorem ok_root_3_1 : run_root_3 T4_1 suffix3958 = some suffix3995 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix3995 = some suffix3995 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix3995 = some suffix3995 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix3995 = some suffix3995 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix3995 = some suffix3995 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix3995 = some suffix3995 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix3995 = some suffix3995 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix3995 = some suffix3995 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix3995 = some suffix3995 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix3995 = some suffix3997 := by decide +kernel

private noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_3.v).add T4_11.v).add v.v) T1_2 T2_4 T3_3 T4_11 v

private theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix3997 = some suffix3997 := by decide +kernel

private theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix3997 = some suffix3997 := by decide +kernel

private theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix3997 = some suffix3998 := by decide +kernel

private theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix3998 = some suffix3999 := by decide +kernel

private theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix3999 = some suffix4000 := by decide +kernel

private theorem ok_root_3_11_5 : run_root_3_11 T5_5 suffix4000 = some suffix4003 := by decide +kernel

private theorem ok_root_3_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.l T4_11.l T5_6.l suffix4004 = some suffix4004 := by decide +kernel

private theorem ok_root_3_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.l T4_11.l T5_6.r suffix4004 = some suffix4004 := by decide +kernel

private theorem ok_root_3_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.l T4_11.r T5_6.l suffix4004 = some suffix4005 := by decide +kernel

private theorem ok_root_3_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.l T4_11.r T5_6.r suffix4005 = some suffix4006 := by decide +kernel

private theorem ok_root_3_11_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.r T4_11.l T5_6.l suffix4006 = some suffix4006 := by decide +kernel

private theorem ok_root_3_11_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.r T4_11.l T5_6.r suffix4006 = some suffix4006 := by decide +kernel

private theorem ok_root_3_11_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.r T4_11.r T5_6.l suffix4006 = some suffix4006 := by decide +kernel

private theorem ok_root_3_11_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.r T4_11.r T5_6.r suffix4006 = some suffix4007 := by decide +kernel

private theorem ok_root_3_11_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.l T4_11.l T5_6.l suffix4007 = some suffix4007 := by decide +kernel

private theorem ok_root_3_11_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.l T4_11.l T5_6.r suffix4007 = some suffix4007 := by decide +kernel

private theorem ok_root_3_11_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.l T4_11.r T5_6.l suffix4007 = some suffix4007 := by decide +kernel

private theorem ok_root_3_11_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.l T4_11.r T5_6.r suffix4007 = some suffix4007 := by decide +kernel

private theorem ok_root_3_11_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.r T4_11.l T5_6.l suffix4007 = some suffix4007 := by decide +kernel

private theorem ok_root_3_11_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.r T4_11.l T5_6.r suffix4007 = some suffix4007 := by decide +kernel

private theorem ok_root_3_11_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.r T4_11.r T5_6.l suffix4007 = some suffix4007 := by decide +kernel

private theorem ok_root_3_11_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.r T4_11.r T5_6.r suffix4007 = some suffix4007 := by decide +kernel

private theorem ok_root_3_11_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.l T4_11.l T5_6.l suffix4007 = some suffix4008 := by decide +kernel

private theorem ok_root_3_11_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.l T4_11.l T5_6.r suffix4008 = some suffix4018 := by decide +kernel

private theorem ok_root_3_11_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.l T4_11.r T5_6.l suffix4018 = some suffix4033 := by decide +kernel

private theorem ok_root_3_11_6_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.l suffix4034 = some suffix4035 := by decide +kernel

private theorem ok_root_3_11_6_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.r suffix4035 = some suffix4036 := by decide +kernel

private theorem ok_root_3_11_6_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.l suffix4036 = some suffix4037 := by decide +kernel

private theorem ok_root_3_11_6_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.r suffix4037 = some suffix4038 := by decide +kernel

private theorem ok_root_3_11_6_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.l suffix4038 = some suffix4039 := by decide +kernel

private theorem ok_root_3_11_6_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.r suffix4039 = some suffix4040 := by decide +kernel

private theorem ok_root_3_11_6_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.l suffix4040 = some suffix4041 := by decide +kernel

private theorem ok_root_3_11_6_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.r suffix4041 = some suffix4042 := by decide +kernel

private theorem ok_root_3_11_6_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.l suffix4042 = some suffix4043 := by decide +kernel

private theorem ok_root_3_11_6_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.r suffix4043 = some suffix4044 := by decide +kernel

private theorem ok_root_3_11_6_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.l suffix4044 = some suffix4045 := by decide +kernel

private theorem ok_root_3_11_6_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.r suffix4045 = some suffix4046 := by decide +kernel

private theorem ok_root_3_11_6_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.l suffix4046 = some suffix4047 := by decide +kernel

private theorem ok_root_3_11_6_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.r suffix4047 = some suffix4048 := by decide +kernel

private theorem ok_root_3_11_6_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.l suffix4048 = some suffix4049 := by decide +kernel

private theorem ok_root_3_11_6_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.r suffix4049 = some suffix4050 := by decide +kernel

private theorem ok_root_3_11_6_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.l suffix4050 = some suffix4083 := by decide +kernel

private theorem ok_root_3_11_6_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.r suffix4083 = some suffix4116 := by decide +kernel

private theorem ok_root_3_11_6_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.l suffix4116 = some suffix4149 := by decide +kernel

private theorem ok_root_3_11_6_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.r suffix4149 = some suffix4182 := by decide +kernel

private theorem ok_root_3_11_6_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.l suffix4182 = some suffix4183 := by decide +kernel

private theorem ok_root_3_11_6_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.r suffix4183 = some suffix4184 := by decide +kernel

private theorem ok_root_3_11_6_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.l suffix4184 = some suffix4185 := by decide +kernel

private theorem ok_root_3_11_6_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.r suffix4185 = some suffix4218 := by decide +kernel

private theorem ok_root_3_11_6_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.l suffix4218 = some suffix4243 := by decide +kernel

private theorem ok_root_3_11_6_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.r suffix4243 = some suffix4272 := by decide +kernel

private theorem ok_root_3_11_6_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.l suffix4272 = some suffix4304 := by decide +kernel

private theorem ok_root_3_11_6_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.r suffix4304 = some suffix4337 := by decide +kernel

private theorem ok_root_3_11_6_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.l suffix4337 = some suffix4338 := by decide +kernel

private theorem ok_root_3_11_6_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.r suffix4338 = some suffix4339 := by decide +kernel

private theorem ok_root_3_11_6_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.l suffix4339 = some suffix4340 := by decide +kernel

private theorem ok_root_3_11_6_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.r suffix4340 = some suffix4372 := by decide +kernel

private theorem ok_root_3_11_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.l T4_11.r T5_6.r suffix4033 = some suffix4372 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_4.l T3_3.l T4_11.r T5_6.r suffix4034 = some suffix4372
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4050)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4042)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4035)
            · exact ok_root_3_11_6_b19_b0
            · exact ok_root_3_11_6_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4037)
            · exact ok_root_3_11_6_b19_b2
            · exact ok_root_3_11_6_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4039)
            · exact ok_root_3_11_6_b19_b4
            · exact ok_root_3_11_6_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4041)
            · exact ok_root_3_11_6_b19_b6
            · exact ok_root_3_11_6_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
            · exact ok_root_3_11_6_b19_b8
            · exact ok_root_3_11_6_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
            · exact ok_root_3_11_6_b19_b10
            · exact ok_root_3_11_6_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
            · exact ok_root_3_11_6_b19_b12
            · exact ok_root_3_11_6_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4049)
            · exact ok_root_3_11_6_b19_b14
            · exact ok_root_3_11_6_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4218)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4182)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4083)
            · exact ok_root_3_11_6_b19_b16
            · exact ok_root_3_11_6_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4149)
            · exact ok_root_3_11_6_b19_b18
            · exact ok_root_3_11_6_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4183)
            · exact ok_root_3_11_6_b19_b20
            · exact ok_root_3_11_6_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4185)
            · exact ok_root_3_11_6_b19_b22
            · exact ok_root_3_11_6_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4337)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4243)
            · exact ok_root_3_11_6_b19_b24
            · exact ok_root_3_11_6_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4304)
            · exact ok_root_3_11_6_b19_b26
            · exact ok_root_3_11_6_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4338)
            · exact ok_root_3_11_6_b19_b28
            · exact ok_root_3_11_6_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4340)
            · exact ok_root_3_11_6_b19_b30
            · exact ok_root_3_11_6_b19_b31

private theorem ok_root_3_11_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.r T4_11.l T5_6.l suffix4372 = some suffix4372 := by decide +kernel

private theorem ok_root_3_11_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.r T4_11.l T5_6.r suffix4372 = some suffix4373 := by decide +kernel

private theorem ok_root_3_11_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.r T4_11.r T5_6.l suffix4373 = some suffix4374 := by decide +kernel

private theorem ok_root_3_11_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.r T4_11.r T5_6.r suffix4374 = some suffix4385 := by decide +kernel

private theorem ok_root_3_11_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.l T4_11.l T5_6.l suffix4385 = some suffix4386 := by decide +kernel

private theorem ok_root_3_11_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.l T4_11.l T5_6.r suffix4386 = some suffix4387 := by decide +kernel

private theorem ok_root_3_11_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.l T4_11.r T5_6.l suffix4387 = some suffix4388 := by decide +kernel

private theorem ok_root_3_11_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.l T4_11.r T5_6.r suffix4388 = some suffix4398 := by decide +kernel

private theorem ok_root_3_11_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.r T4_11.l T5_6.l suffix4398 = some suffix4398 := by decide +kernel

private theorem ok_root_3_11_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.r T4_11.l T5_6.r suffix4398 = some suffix4398 := by decide +kernel

private theorem ok_root_3_11_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_3.r T4_11.r T5_6.l suffix4398 = some suffix4399 := by decide +kernel

private theorem ok_root_3_11_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_3.r T4_11.r T5_6.r suffix4399 = some suffix4402 := by decide +kernel

private theorem ok_root_3_11_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_3.v).add T4_11.v).add T5_6.v) T1_2 T2_4 T3_3 T4_11 T5_6 suffix4003 = some suffix4402 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_4 T3_3 T4_11 T5_6 suffix4004 = some suffix4402
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4006)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4004)
            · exact ok_root_3_11_6_b0
            · exact ok_root_3_11_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4005)
            · exact ok_root_3_11_6_b2
            · exact ok_root_3_11_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4006)
            · exact ok_root_3_11_6_b4
            · exact ok_root_3_11_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4006)
            · exact ok_root_3_11_6_b6
            · exact ok_root_3_11_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
            · exact ok_root_3_11_6_b8
            · exact ok_root_3_11_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
            · exact ok_root_3_11_6_b10
            · exact ok_root_3_11_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
            · exact ok_root_3_11_6_b12
            · exact ok_root_3_11_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
            · exact ok_root_3_11_6_b14
            · exact ok_root_3_11_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4385)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4372)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4008)
            · exact ok_root_3_11_6_b16
            · exact ok_root_3_11_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
            · exact ok_root_3_11_6_b18
            · exact ok_root_3_11_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4372)
            · exact ok_root_3_11_6_b20
            · exact ok_root_3_11_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4374)
            · exact ok_root_3_11_6_b22
            · exact ok_root_3_11_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4398)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4386)
            · exact ok_root_3_11_6_b24
            · exact ok_root_3_11_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4388)
            · exact ok_root_3_11_6_b26
            · exact ok_root_3_11_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4398)
            · exact ok_root_3_11_6_b28
            · exact ok_root_3_11_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
            · exact ok_root_3_11_6_b30
            · exact ok_root_3_11_6_b31

private theorem ok_root_3_11_7 : run_root_3_11 T5_7 suffix4402 = some suffix4610 := by decide +kernel

private theorem ok_root_3_11_8 : run_root_3_11 T5_8 suffix4610 = some suffix4611 := by decide +kernel

private theorem ok_root_3_11_9 : run_root_3_11 T5_9 suffix4611 = some suffix4611 := by decide +kernel

private theorem ok_root_3_11_10 : run_root_3_11 T5_10 suffix4611 = some suffix4611 := by decide +kernel

private theorem ok_root_3_11_11 : run_root_3_11 T5_11 suffix4611 = some suffix4611 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix3997 = some suffix4611 := by
  have h12 : allH [] run_root_3_11 suffix4611 = some suffix4611 := rfl
  have h11 := prepend (f := run_root_3_11) ok_root_3_11_11 h12
  have h10 := prepend (f := run_root_3_11) ok_root_3_11_10 h11
  have h9 := prepend (f := run_root_3_11) ok_root_3_11_9 h10
  have h8 := prepend (f := run_root_3_11) ok_root_3_11_8 h9
  have h7 := prepend (f := run_root_3_11) ok_root_3_11_7 h8
  have h6 := prepend (f := run_root_3_11) ok_root_3_11_6 h7
  have h5 := prepend (f := run_root_3_11) ok_root_3_11_5 h6
  have h4 := prepend (f := run_root_3_11) ok_root_3_11_4 h5
  have h3 := prepend (f := run_root_3_11) ok_root_3_11_3 h4
  have h2 := prepend (f := run_root_3_11) ok_root_3_11_2 h3
  have h1 := prepend (f := run_root_3_11) ok_root_3_11_1 h2
  have h0 := prepend (f := run_root_3_11) ok_root_3_11_0 h1
  exact h0

private theorem ok_root_3 : run_root T3_3 suffix1087 = some suffix4611 := by
  have h12 : allH [] run_root_3 suffix4611 = some suffix4611 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix4611 = some suffix4661 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix4661 = some suffix4666 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4666 = some suffix4667 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4667 = some suffix4671 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4671 = some suffix4687 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4687 = some suffix4719 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4719 = some suffix4734 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4734 = some suffix4744 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_4.v) T1_2 T2_4 L3 L4 L5 suffix0 = some suffix4744 := by
  have h12 : allH [] run_root suffix4744 = some suffix4744 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_04

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_2_4 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_4 L3 L4 L5 hs_2_4 = true := by
  rw [Replay02_04.original]
  exact Replay02_04.checked
#print axioms sub2_2_4
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_2_4 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
