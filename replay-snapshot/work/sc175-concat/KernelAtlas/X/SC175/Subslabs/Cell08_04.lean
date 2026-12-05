import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell08_04
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_4.v).add v.v) T1_8 T2_4 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix1 = some suffix5 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix5 = some suffix21 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix21 = some suffix53 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix53 = some suffix68 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix68 = some suffix78 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix78 = some suffix89 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix89 = some suffix110 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_4.v).add T3_8.v).add v.v) T1_8 T2_4 T3_8 v L5

private noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_8.v).add T4_0.v).add v.v) T1_8 T2_4 T3_8 T4_0 v

private theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix110 = some suffix228 := by decide +kernel

private theorem ok_root_8_0_1 : run_root_8_0 T5_1 suffix228 = some suffix443 := by decide +kernel

private theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix443 = some suffix445 := by decide +kernel

private theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix445 = some suffix445 := by decide +kernel

private theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix445 = some suffix445 := by decide +kernel

private theorem ok_root_8_0_5 : run_root_8_0 T5_5 suffix445 = some suffix445 := by decide +kernel

private theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix445 = some suffix445 := by decide +kernel

private theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix445 = some suffix445 := by decide +kernel

private theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix445 = some suffix445 := by decide +kernel

private theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix445 = some suffix445 := by decide +kernel

private theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix445 = some suffix445 := by decide +kernel

private theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix445 = some suffix445 := by decide +kernel

private theorem ok_root_8_0 : run_root_8 T4_0 suffix110 = some suffix445 := by
  have h12 : allH [] run_root_8_0 suffix445 = some suffix445 := rfl
  have h11 := prepend (f := run_root_8_0) ok_root_8_0_11 h12
  have h10 := prepend (f := run_root_8_0) ok_root_8_0_10 h11
  have h9 := prepend (f := run_root_8_0) ok_root_8_0_9 h10
  have h8 := prepend (f := run_root_8_0) ok_root_8_0_8 h9
  have h7 := prepend (f := run_root_8_0) ok_root_8_0_7 h8
  have h6 := prepend (f := run_root_8_0) ok_root_8_0_6 h7
  have h5 := prepend (f := run_root_8_0) ok_root_8_0_5 h6
  have h4 := prepend (f := run_root_8_0) ok_root_8_0_4 h5
  have h3 := prepend (f := run_root_8_0) ok_root_8_0_3 h4
  have h2 := prepend (f := run_root_8_0) ok_root_8_0_2 h3
  have h1 := prepend (f := run_root_8_0) ok_root_8_0_1 h2
  have h0 := prepend (f := run_root_8_0) ok_root_8_0_0 h1
  exact h0

private theorem ok_root_8_1 : run_root_8 T4_1 suffix445 = some suffix447 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix447 = some suffix447 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix447 = some suffix447 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix447 = some suffix447 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix447 = some suffix449 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix449 = some suffix449 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix449 = some suffix449 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix449 = some suffix449 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix449 = some suffix451 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix451 = some suffix461 := by decide +kernel

private noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_8.v).add T4_11.v).add v.v) T1_8 T2_4 T3_8 T4_11 v

private theorem ok_root_8_11_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_8.l T4_11.l T5_0.l suffix462 = some suffix463 := by decide +kernel

private theorem ok_root_8_11_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_8.l T4_11.l T5_0.r suffix463 = some suffix464 := by decide +kernel

private theorem ok_root_8_11_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_8.l T4_11.r T5_0.l suffix464 = some suffix464 := by decide +kernel

private theorem ok_root_8_11_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_8.l T4_11.r T5_0.r suffix464 = some suffix465 := by decide +kernel

private theorem ok_root_8_11_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_8.r T4_11.l T5_0.l suffix465 = some suffix466 := by decide +kernel

private theorem ok_root_8_11_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_8.r T4_11.l T5_0.r suffix466 = some suffix467 := by decide +kernel

private theorem ok_root_8_11_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_8.r T4_11.r T5_0.l suffix467 = some suffix468 := by decide +kernel

private theorem ok_root_8_11_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_8.r T4_11.r T5_0.r suffix468 = some suffix469 := by decide +kernel

private theorem ok_root_8_11_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_8.l T4_11.l T5_0.l suffix469 = some suffix469 := by decide +kernel

private theorem ok_root_8_11_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_8.l T4_11.l T5_0.r suffix469 = some suffix469 := by decide +kernel

private theorem ok_root_8_11_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_8.l T4_11.r T5_0.l suffix469 = some suffix469 := by decide +kernel

private theorem ok_root_8_11_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_8.l T4_11.r T5_0.r suffix469 = some suffix469 := by decide +kernel

private theorem ok_root_8_11_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_8.r T4_11.l T5_0.l suffix469 = some suffix469 := by decide +kernel

private theorem ok_root_8_11_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_8.r T4_11.l T5_0.r suffix469 = some suffix469 := by decide +kernel

private theorem ok_root_8_11_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_8.r T4_11.r T5_0.l suffix469 = some suffix469 := by decide +kernel

private theorem ok_root_8_11_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_8.r T4_11.r T5_0.r suffix469 = some suffix469 := by decide +kernel

private theorem ok_root_8_11_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_8.l T4_11.l T5_0.l suffix469 = some suffix477 := by decide +kernel

private theorem ok_root_8_11_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_8.l T4_11.l T5_0.r suffix477 = some suffix490 := by decide +kernel

private theorem ok_root_8_11_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_8.l T4_11.r T5_0.l suffix490 = some suffix493 := by decide +kernel

private theorem ok_root_8_11_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.l T3_8.l T4_11.r T5_0.r suffix493 = some suffix506 := by decide +kernel

private theorem ok_root_8_11_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_8.r T4_11.l T5_0.l suffix506 = some suffix523 := by decide +kernel

private theorem ok_root_8_11_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_8.r T4_11.l T5_0.r suffix523 = some suffix638 := by decide +kernel

private theorem ok_root_8_11_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_8.r T4_11.r T5_0.l suffix638 = some suffix654 := by decide +kernel

private theorem ok_root_8_11_0_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.l suffix655 = some suffix656 := by decide +kernel

private theorem ok_root_8_11_0_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.r suffix656 = some suffix657 := by decide +kernel

private theorem ok_root_8_11_0_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.l suffix657 = some suffix658 := by decide +kernel

private theorem ok_root_8_11_0_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.r suffix658 = some suffix659 := by decide +kernel

private theorem ok_root_8_11_0_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.l suffix659 = some suffix660 := by decide +kernel

private theorem ok_root_8_11_0_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.r suffix660 = some suffix661 := by decide +kernel

private theorem ok_root_8_11_0_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.l suffix661 = some suffix662 := by decide +kernel

private theorem ok_root_8_11_0_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.r suffix662 = some suffix663 := by decide +kernel

private theorem ok_root_8_11_0_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.l suffix663 = some suffix664 := by decide +kernel

private theorem ok_root_8_11_0_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.r suffix664 = some suffix665 := by decide +kernel

private theorem ok_root_8_11_0_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.l suffix665 = some suffix665 := by decide +kernel

private theorem ok_root_8_11_0_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.r suffix665 = some suffix666 := by decide +kernel

private theorem ok_root_8_11_0_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.l suffix666 = some suffix667 := by decide +kernel

private theorem ok_root_8_11_0_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.r suffix667 = some suffix668 := by decide +kernel

private theorem ok_root_8_11_0_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.l suffix668 = some suffix669 := by decide +kernel

private theorem ok_root_8_11_0_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.r suffix669 = some suffix670 := by decide +kernel

private theorem ok_root_8_11_0_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.l suffix670 = some suffix703 := by decide +kernel

private theorem ok_root_8_11_0_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.r suffix703 = some suffix736 := by decide +kernel

private theorem ok_root_8_11_0_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.l suffix736 = some suffix767 := by decide +kernel

private theorem ok_root_8_11_0_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.r suffix767 = some suffix800 := by decide +kernel

private theorem ok_root_8_11_0_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.l suffix800 = some suffix833 := by decide +kernel

private theorem ok_root_8_11_0_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.r suffix833 = some suffix866 := by decide +kernel

private theorem ok_root_8_11_0_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.l suffix866 = some suffix899 := by decide +kernel

private theorem ok_root_8_11_0_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.r suffix899 = some suffix932 := by decide +kernel

private theorem ok_root_8_11_0_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.l suffix932 = some suffix933 := by decide +kernel

private theorem ok_root_8_11_0_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.r suffix933 = some suffix934 := by decide +kernel

private theorem ok_root_8_11_0_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.l suffix934 = some suffix935 := by decide +kernel

private theorem ok_root_8_11_0_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.r suffix935 = some suffix936 := by decide +kernel

private theorem ok_root_8_11_0_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.l suffix936 = some suffix937 := by decide +kernel

private theorem ok_root_8_11_0_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.r suffix937 = some suffix966 := by decide +kernel

private theorem ok_root_8_11_0_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.l suffix966 = some suffix967 := by decide +kernel

private theorem ok_root_8_11_0_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.r suffix967 = some suffix1000 := by decide +kernel

private theorem ok_root_8_11_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.l T3_8.r T4_11.r T5_0.r suffix654 = some suffix1000 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_4.l T3_8.r T4_11.r T5_0.r suffix655 = some suffix1000
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
            · exact ok_root_8_11_0_b23_b0
            · exact ok_root_8_11_0_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix658)
            · exact ok_root_8_11_0_b23_b2
            · exact ok_root_8_11_0_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
            · exact ok_root_8_11_0_b23_b4
            · exact ok_root_8_11_0_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
            · exact ok_root_8_11_0_b23_b6
            · exact ok_root_8_11_0_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
            · exact ok_root_8_11_0_b23_b8
            · exact ok_root_8_11_0_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
            · exact ok_root_8_11_0_b23_b10
            · exact ok_root_8_11_0_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_8_11_0_b23_b12
            · exact ok_root_8_11_0_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_8_11_0_b23_b14
            · exact ok_root_8_11_0_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix800)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix703)
            · exact ok_root_8_11_0_b23_b16
            · exact ok_root_8_11_0_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix767)
            · exact ok_root_8_11_0_b23_b18
            · exact ok_root_8_11_0_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix833)
            · exact ok_root_8_11_0_b23_b20
            · exact ok_root_8_11_0_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix899)
            · exact ok_root_8_11_0_b23_b22
            · exact ok_root_8_11_0_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix933)
            · exact ok_root_8_11_0_b23_b24
            · exact ok_root_8_11_0_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix935)
            · exact ok_root_8_11_0_b23_b26
            · exact ok_root_8_11_0_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix937)
            · exact ok_root_8_11_0_b23_b28
            · exact ok_root_8_11_0_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
            · exact ok_root_8_11_0_b23_b30
            · exact ok_root_8_11_0_b23_b31

private theorem ok_root_8_11_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.r T3_8.l T4_11.l T5_0.l suffix1000 = some suffix1000 := by decide +kernel

private theorem ok_root_8_11_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.r T3_8.l T4_11.l T5_0.r suffix1000 = some suffix1001 := by decide +kernel

private theorem ok_root_8_11_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.r T3_8.l T4_11.r T5_0.l suffix1001 = some suffix1001 := by decide +kernel

private theorem ok_root_8_11_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.r T3_8.l T4_11.r T5_0.r suffix1001 = some suffix1001 := by decide +kernel

private theorem ok_root_8_11_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.r T3_8.r T4_11.l T5_0.l suffix1001 = some suffix1002 := by decide +kernel

private theorem ok_root_8_11_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.r T3_8.r T4_11.l T5_0.r suffix1002 = some suffix1003 := by decide +kernel

private theorem ok_root_8_11_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.r T3_8.r T4_11.r T5_0.l suffix1003 = some suffix1004 := by decide +kernel

private theorem ok_root_8_11_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.r T3_8.r T4_11.r T5_0.r suffix1004 = some suffix1009 := by decide +kernel

private theorem ok_root_8_11_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_8.v).add T4_11.v).add T5_0.v) T1_8 T2_4 T3_8 T4_11 T5_0 suffix461 = some suffix1009 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_4 T3_8 T4_11 T5_0 suffix462 = some suffix1009
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix465)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix463)
            · exact ok_root_8_11_0_b0
            · exact ok_root_8_11_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
            · exact ok_root_8_11_0_b2
            · exact ok_root_8_11_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix466)
            · exact ok_root_8_11_0_b4
            · exact ok_root_8_11_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
            · exact ok_root_8_11_0_b6
            · exact ok_root_8_11_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_8_11_0_b8
            · exact ok_root_8_11_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_8_11_0_b10
            · exact ok_root_8_11_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_8_11_0_b12
            · exact ok_root_8_11_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_8_11_0_b14
            · exact ok_root_8_11_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
            · exact ok_root_8_11_0_b16
            · exact ok_root_8_11_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
            · exact ok_root_8_11_0_b18
            · exact ok_root_8_11_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix523)
            · exact ok_root_8_11_0_b20
            · exact ok_root_8_11_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
            · exact ok_root_8_11_0_b22
            · exact ok_root_8_11_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_8_11_0_b24
            · exact ok_root_8_11_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
            · exact ok_root_8_11_0_b26
            · exact ok_root_8_11_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
            · exact ok_root_8_11_0_b28
            · exact ok_root_8_11_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1004)
            · exact ok_root_8_11_0_b30
            · exact ok_root_8_11_0_b31

private theorem ok_root_8_11_1 : run_root_8_11 T5_1 suffix1009 = some suffix1160 := by decide +kernel

private theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix1160 = some suffix1161 := by decide +kernel

private theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix1161 = some suffix1161 := by decide +kernel

private theorem ok_root_8_11_4 : run_root_8_11 T5_4 suffix1161 = some suffix1161 := by decide +kernel

private theorem ok_root_8_11_5 : run_root_8_11 T5_5 suffix1161 = some suffix1161 := by decide +kernel

private theorem ok_root_8_11_6 : run_root_8_11 T5_6 suffix1161 = some suffix1161 := by decide +kernel

private theorem ok_root_8_11_7 : run_root_8_11 T5_7 suffix1161 = some suffix1161 := by decide +kernel

private theorem ok_root_8_11_8 : run_root_8_11 T5_8 suffix1161 = some suffix1161 := by decide +kernel

private theorem ok_root_8_11_9 : run_root_8_11 T5_9 suffix1161 = some suffix1161 := by decide +kernel

private theorem ok_root_8_11_10 : run_root_8_11 T5_10 suffix1161 = some suffix1161 := by decide +kernel

private theorem ok_root_8_11_11 : run_root_8_11 T5_11 suffix1161 = some suffix1165 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix461 = some suffix1165 := by
  have h12 : allH [] run_root_8_11 suffix1165 = some suffix1165 := rfl
  have h11 := prepend (f := run_root_8_11) ok_root_8_11_11 h12
  have h10 := prepend (f := run_root_8_11) ok_root_8_11_10 h11
  have h9 := prepend (f := run_root_8_11) ok_root_8_11_9 h10
  have h8 := prepend (f := run_root_8_11) ok_root_8_11_8 h9
  have h7 := prepend (f := run_root_8_11) ok_root_8_11_7 h8
  have h6 := prepend (f := run_root_8_11) ok_root_8_11_6 h7
  have h5 := prepend (f := run_root_8_11) ok_root_8_11_5 h6
  have h4 := prepend (f := run_root_8_11) ok_root_8_11_4 h5
  have h3 := prepend (f := run_root_8_11) ok_root_8_11_3 h4
  have h2 := prepend (f := run_root_8_11) ok_root_8_11_2 h3
  have h1 := prepend (f := run_root_8_11) ok_root_8_11_1 h2
  have h0 := prepend (f := run_root_8_11) ok_root_8_11_0 h1
  exact h0

private theorem ok_root_8 : run_root T3_8 suffix110 = some suffix1165 := by
  have h12 : allH [] run_root_8 suffix1165 = some suffix1165 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_4.v).add T3_9.v).add v.v) T1_8 T2_4 T3_9 v L5

private noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_9.v).add T4_0.v).add v.v) T1_8 T2_4 T3_9 T4_0 v

private theorem ok_root_9_0_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.l T4_0.l T5_0.l suffix1166 = some suffix1167 := by decide +kernel

private theorem ok_root_9_0_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.l T4_0.l T5_0.r suffix1167 = some suffix1168 := by decide +kernel

private theorem ok_root_9_0_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.l T4_0.r T5_0.l suffix1168 = some suffix1168 := by decide +kernel

private theorem ok_root_9_0_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.l T4_0.r T5_0.r suffix1168 = some suffix1169 := by decide +kernel

private theorem ok_root_9_0_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.r T4_0.l T5_0.l suffix1169 = some suffix1169 := by decide +kernel

private theorem ok_root_9_0_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.r T4_0.l T5_0.r suffix1169 = some suffix1170 := by decide +kernel

private theorem ok_root_9_0_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.r T4_0.r T5_0.l suffix1170 = some suffix1170 := by decide +kernel

private theorem ok_root_9_0_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.r T4_0.r T5_0.r suffix1170 = some suffix1171 := by decide +kernel

private theorem ok_root_9_0_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.l T4_0.l T5_0.l suffix1171 = some suffix1171 := by decide +kernel

private theorem ok_root_9_0_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.l T4_0.l T5_0.r suffix1171 = some suffix1171 := by decide +kernel

private theorem ok_root_9_0_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.l T4_0.r T5_0.l suffix1171 = some suffix1171 := by decide +kernel

private theorem ok_root_9_0_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.l T4_0.r T5_0.r suffix1171 = some suffix1171 := by decide +kernel

private theorem ok_root_9_0_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.r T4_0.l T5_0.l suffix1171 = some suffix1171 := by decide +kernel

private theorem ok_root_9_0_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.r T4_0.l T5_0.r suffix1171 = some suffix1171 := by decide +kernel

private theorem ok_root_9_0_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.r T4_0.r T5_0.l suffix1171 = some suffix1171 := by decide +kernel

private theorem ok_root_9_0_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.r T4_0.r T5_0.r suffix1171 = some suffix1171 := by decide +kernel

private theorem ok_root_9_0_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.l T4_0.l T5_0.l suffix1171 = some suffix1172 := by decide +kernel

private theorem ok_root_9_0_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.l suffix1173 = some suffix1174 := by decide +kernel

private theorem ok_root_9_0_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.r suffix1174 = some suffix1207 := by decide +kernel

private theorem ok_root_9_0_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.l suffix1207 = some suffix1208 := by decide +kernel

private theorem ok_root_9_0_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.r suffix1208 = some suffix1209 := by decide +kernel

private theorem ok_root_9_0_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.l suffix1209 = some suffix1210 := by decide +kernel

private theorem ok_root_9_0_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.r suffix1210 = some suffix1211 := by decide +kernel

private theorem ok_root_9_0_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.l suffix1211 = some suffix1212 := by decide +kernel

private theorem ok_root_9_0_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.r suffix1212 = some suffix1213 := by decide +kernel

private theorem ok_root_9_0_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.l suffix1213 = some suffix1214 := by decide +kernel

private theorem ok_root_9_0_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.r suffix1214 = some suffix1215 := by decide +kernel

private theorem ok_root_9_0_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.l suffix1215 = some suffix1215 := by decide +kernel

private theorem ok_root_9_0_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.r suffix1215 = some suffix1216 := by decide +kernel

private theorem ok_root_9_0_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.l suffix1216 = some suffix1217 := by decide +kernel

private theorem ok_root_9_0_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.r suffix1217 = some suffix1218 := by decide +kernel

private theorem ok_root_9_0_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.l suffix1218 = some suffix1219 := by decide +kernel

private theorem ok_root_9_0_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.r suffix1219 = some suffix1220 := by decide +kernel

private theorem ok_root_9_0_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.l suffix1220 = some suffix1253 := by decide +kernel

private theorem ok_root_9_0_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.r suffix1253 = some suffix1286 := by decide +kernel

private theorem ok_root_9_0_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.l suffix1286 = some suffix1287 := by decide +kernel

private theorem ok_root_9_0_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.r suffix1287 = some suffix1320 := by decide +kernel

private theorem ok_root_9_0_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.l suffix1320 = some suffix1321 := by decide +kernel

private theorem ok_root_9_0_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.r suffix1321 = some suffix1354 := by decide +kernel

private theorem ok_root_9_0_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.l suffix1354 = some suffix1355 := by decide +kernel

private theorem ok_root_9_0_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.r suffix1355 = some suffix1388 := by decide +kernel

private theorem ok_root_9_0_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.l suffix1388 = some suffix1389 := by decide +kernel

private theorem ok_root_9_0_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.r suffix1389 = some suffix1422 := by decide +kernel

private theorem ok_root_9_0_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.l suffix1422 = some suffix1423 := by decide +kernel

private theorem ok_root_9_0_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.r suffix1423 = some suffix1452 := by decide +kernel

private theorem ok_root_9_0_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.l suffix1452 = some suffix1453 := by decide +kernel

private theorem ok_root_9_0_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.r suffix1453 = some suffix1486 := by decide +kernel

private theorem ok_root_9_0_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.l suffix1486 = some suffix1487 := by decide +kernel

private theorem ok_root_9_0_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.r suffix1487 = some suffix1520 := by decide +kernel

private theorem ok_root_9_0_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.l T4_0.l T5_0.r suffix1172 = some suffix1520 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_4.l T3_9.l T4_0.l T5_0.r suffix1173 = some suffix1520
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
            · exact ok_root_9_0_0_b17_b0
            · exact ok_root_9_0_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
            · exact ok_root_9_0_0_b17_b2
            · exact ok_root_9_0_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
            · exact ok_root_9_0_0_b17_b4
            · exact ok_root_9_0_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
            · exact ok_root_9_0_0_b17_b6
            · exact ok_root_9_0_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1214)
            · exact ok_root_9_0_0_b17_b8
            · exact ok_root_9_0_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1215)
            · exact ok_root_9_0_0_b17_b10
            · exact ok_root_9_0_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1217)
            · exact ok_root_9_0_0_b17_b12
            · exact ok_root_9_0_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
            · exact ok_root_9_0_0_b17_b14
            · exact ok_root_9_0_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1253)
            · exact ok_root_9_0_0_b17_b16
            · exact ok_root_9_0_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
            · exact ok_root_9_0_0_b17_b18
            · exact ok_root_9_0_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
            · exact ok_root_9_0_0_b17_b20
            · exact ok_root_9_0_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
            · exact ok_root_9_0_0_b17_b22
            · exact ok_root_9_0_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1389)
            · exact ok_root_9_0_0_b17_b24
            · exact ok_root_9_0_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
            · exact ok_root_9_0_0_b17_b26
            · exact ok_root_9_0_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
            · exact ok_root_9_0_0_b17_b28
            · exact ok_root_9_0_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
            · exact ok_root_9_0_0_b17_b30
            · exact ok_root_9_0_0_b17_b31

private theorem ok_root_9_0_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.l T4_0.r T5_0.l suffix1520 = some suffix1520 := by decide +kernel

private theorem ok_root_9_0_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.l T4_0.r T5_0.r suffix1520 = some suffix1557 := by decide +kernel

private theorem ok_root_9_0_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.r T4_0.l T5_0.l suffix1557 = some suffix1558 := by decide +kernel

private theorem ok_root_9_0_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.r T4_0.l T5_0.r suffix1558 = some suffix1665 := by decide +kernel

private theorem ok_root_9_0_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.r T4_0.r T5_0.l suffix1665 = some suffix1665 := by decide +kernel

private theorem ok_root_9_0_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.r T4_0.r T5_0.r suffix1665 = some suffix1696 := by decide +kernel

private theorem ok_root_9_0_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_4.r T3_9.l T4_0.l T5_0.l suffix1696 = some suffix1697 := by decide +kernel

private theorem ok_root_9_0_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_4.r T3_9.l T4_0.l T5_0.r suffix1697 = some suffix1710 := by decide +kernel

private theorem ok_root_9_0_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_4.r T3_9.l T4_0.r T5_0.l suffix1710 = some suffix1710 := by decide +kernel

private theorem ok_root_9_0_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_4.r T3_9.l T4_0.r T5_0.r suffix1710 = some suffix1712 := by decide +kernel

private theorem ok_root_9_0_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_4.r T3_9.r T4_0.l T5_0.l suffix1712 = some suffix1713 := by decide +kernel

private theorem ok_root_9_0_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_4.r T3_9.r T4_0.l T5_0.r suffix1713 = some suffix1735 := by decide +kernel

private theorem ok_root_9_0_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_4.r T3_9.r T4_0.r T5_0.l suffix1735 = some suffix1735 := by decide +kernel

private theorem ok_root_9_0_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_4.r T3_9.r T4_0.r T5_0.r suffix1735 = some suffix1738 := by decide +kernel

private theorem ok_root_9_0_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_9.v).add T4_0.v).add T5_0.v) T1_8 T2_4 T3_9 T4_0 T5_0 suffix1165 = some suffix1738 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_4 T3_9 T4_0 T5_0 suffix1166 = some suffix1738
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1169)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1167)
            · exact ok_root_9_0_0_b0
            · exact ok_root_9_0_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1168)
            · exact ok_root_9_0_0_b2
            · exact ok_root_9_0_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1169)
            · exact ok_root_9_0_0_b4
            · exact ok_root_9_0_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
            · exact ok_root_9_0_0_b6
            · exact ok_root_9_0_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
            · exact ok_root_9_0_0_b8
            · exact ok_root_9_0_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
            · exact ok_root_9_0_0_b10
            · exact ok_root_9_0_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
            · exact ok_root_9_0_0_b12
            · exact ok_root_9_0_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
            · exact ok_root_9_0_0_b14
            · exact ok_root_9_0_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1696)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1557)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1172)
            · exact ok_root_9_0_0_b16
            · exact ok_root_9_0_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
            · exact ok_root_9_0_0_b18
            · exact ok_root_9_0_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1558)
            · exact ok_root_9_0_0_b20
            · exact ok_root_9_0_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
            · exact ok_root_9_0_0_b22
            · exact ok_root_9_0_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1712)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1697)
            · exact ok_root_9_0_0_b24
            · exact ok_root_9_0_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1710)
            · exact ok_root_9_0_0_b26
            · exact ok_root_9_0_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1713)
            · exact ok_root_9_0_0_b28
            · exact ok_root_9_0_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
            · exact ok_root_9_0_0_b30
            · exact ok_root_9_0_0_b31

private theorem ok_root_9_0_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_4.l T3_9.l T4_0.l T5_1.l suffix1739 = some suffix1740 := by decide +kernel

private theorem ok_root_9_0_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_4.l T3_9.l T4_0.l T5_1.r suffix1740 = some suffix1741 := by decide +kernel

private theorem ok_root_9_0_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_4.l T3_9.l T4_0.r T5_1.l suffix1741 = some suffix1742 := by decide +kernel

private theorem ok_root_9_0_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_4.l T3_9.l T4_0.r T5_1.r suffix1742 = some suffix1743 := by decide +kernel

private theorem ok_root_9_0_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_4.l T3_9.r T4_0.l T5_1.l suffix1743 = some suffix1744 := by decide +kernel

private theorem ok_root_9_0_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_4.l T3_9.r T4_0.l T5_1.r suffix1744 = some suffix1745 := by decide +kernel

private theorem ok_root_9_0_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_4.l T3_9.r T4_0.r T5_1.l suffix1745 = some suffix1746 := by decide +kernel

private theorem ok_root_9_0_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_4.l T3_9.r T4_0.r T5_1.r suffix1746 = some suffix1747 := by decide +kernel

private theorem ok_root_9_0_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_4.r T3_9.l T4_0.l T5_1.l suffix1747 = some suffix1748 := by decide +kernel

private theorem ok_root_9_0_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_4.r T3_9.l T4_0.l T5_1.r suffix1748 = some suffix1748 := by decide +kernel

private theorem ok_root_9_0_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_4.r T3_9.l T4_0.r T5_1.l suffix1748 = some suffix1748 := by decide +kernel

private theorem ok_root_9_0_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_4.r T3_9.l T4_0.r T5_1.r suffix1748 = some suffix1748 := by decide +kernel

private theorem ok_root_9_0_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_4.r T3_9.r T4_0.l T5_1.l suffix1748 = some suffix1748 := by decide +kernel

private theorem ok_root_9_0_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_4.r T3_9.r T4_0.l T5_1.r suffix1748 = some suffix1748 := by decide +kernel

private theorem ok_root_9_0_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_4.r T3_9.r T4_0.r T5_1.l suffix1748 = some suffix1749 := by decide +kernel

private theorem ok_root_9_0_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_4.r T3_9.r T4_0.r T5_1.r suffix1749 = some suffix1750 := by decide +kernel

private theorem ok_root_9_0_1_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.l T5_1.l.l suffix1751 = some suffix1784 := by decide +kernel

private theorem ok_root_9_0_1_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.l T5_1.l.r suffix1784 = some suffix1815 := by decide +kernel

private theorem ok_root_9_0_1_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.r T5_1.l.l suffix1815 = some suffix1848 := by decide +kernel

private theorem ok_root_9_0_1_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.r T5_1.l.r suffix1848 = some suffix1879 := by decide +kernel

private theorem ok_root_9_0_1_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.l T5_1.l.l suffix1879 = some suffix1912 := by decide +kernel

private theorem ok_root_9_0_1_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.l T5_1.l.r suffix1912 = some suffix1913 := by decide +kernel

private theorem ok_root_9_0_1_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.r T5_1.l.l suffix1913 = some suffix1946 := by decide +kernel

private theorem ok_root_9_0_1_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.r T5_1.l.r suffix1946 = some suffix1979 := by decide +kernel

private theorem ok_root_9_0_1_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.l T5_1.l.l suffix1979 = some suffix1980 := by decide +kernel

private theorem ok_root_9_0_1_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.l T5_1.l.r suffix1980 = some suffix1981 := by decide +kernel

private theorem ok_root_9_0_1_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.r T5_1.l.l suffix1981 = some suffix1982 := by decide +kernel

private theorem ok_root_9_0_1_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.r T5_1.l.r suffix1982 = some suffix1983 := by decide +kernel

private theorem ok_root_9_0_1_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.l T5_1.l.l suffix1983 = some suffix1984 := by decide +kernel

private theorem ok_root_9_0_1_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.l T5_1.l.r suffix1984 = some suffix1985 := by decide +kernel

private theorem ok_root_9_0_1_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.r T5_1.l.l suffix1985 = some suffix1986 := by decide +kernel

private theorem ok_root_9_0_1_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.r T5_1.l.r suffix1986 = some suffix1987 := by decide +kernel

private theorem ok_root_9_0_1_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.l T5_1.l.l suffix1987 = some suffix2020 := by decide +kernel

private theorem ok_root_9_0_1_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.l T5_1.l.r suffix2020 = some suffix2053 := by decide +kernel

private theorem ok_root_9_0_1_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.r T5_1.l.l suffix2053 = some suffix2086 := by decide +kernel

private theorem ok_root_9_0_1_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.r T5_1.l.r suffix2086 = some suffix2119 := by decide +kernel

private theorem ok_root_9_0_1_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.l T5_1.l.l suffix2119 = some suffix2152 := by decide +kernel

private theorem ok_root_9_0_1_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.l T5_1.l.r suffix2152 = some suffix2185 := by decide +kernel

private theorem ok_root_9_0_1_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.r T5_1.l.l suffix2185 = some suffix2218 := by decide +kernel

private theorem ok_root_9_0_1_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.r T5_1.l.r suffix2218 = some suffix2251 := by decide +kernel

private theorem ok_root_9_0_1_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.l T5_1.l.l suffix2251 = some suffix2284 := by decide +kernel

private theorem ok_root_9_0_1_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.l T5_1.l.r suffix2284 = some suffix2285 := by decide +kernel

private theorem ok_root_9_0_1_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.r T5_1.l.l suffix2285 = some suffix2318 := by decide +kernel

private theorem ok_root_9_0_1_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.r T5_1.l.r suffix2318 = some suffix2351 := by decide +kernel

private theorem ok_root_9_0_1_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.l T5_1.l.l suffix2351 = some suffix2384 := by decide +kernel

private theorem ok_root_9_0_1_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.l T5_1.l.r suffix2384 = some suffix2416 := by decide +kernel

private theorem ok_root_9_0_1_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.r T5_1.l.l suffix2416 = some suffix2449 := by decide +kernel

private theorem ok_root_9_0_1_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.r T5_1.l.r suffix2449 = some suffix2482 := by decide +kernel

private theorem ok_root_9_0_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_4.l T3_9.l T4_0.l T5_1.l suffix1750 = some suffix2482 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_4.l T3_9.l T4_0.l T5_1.l suffix1751 = some suffix2482
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1987)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1784)
            · exact ok_root_9_0_1_b16_b0
            · exact ok_root_9_0_1_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1848)
            · exact ok_root_9_0_1_b16_b2
            · exact ok_root_9_0_1_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1912)
            · exact ok_root_9_0_1_b16_b4
            · exact ok_root_9_0_1_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1946)
            · exact ok_root_9_0_1_b16_b6
            · exact ok_root_9_0_1_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1980)
            · exact ok_root_9_0_1_b16_b8
            · exact ok_root_9_0_1_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1982)
            · exact ok_root_9_0_1_b16_b10
            · exact ok_root_9_0_1_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1984)
            · exact ok_root_9_0_1_b16_b12
            · exact ok_root_9_0_1_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
            · exact ok_root_9_0_1_b16_b14
            · exact ok_root_9_0_1_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2020)
            · exact ok_root_9_0_1_b16_b16
            · exact ok_root_9_0_1_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2086)
            · exact ok_root_9_0_1_b16_b18
            · exact ok_root_9_0_1_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2152)
            · exact ok_root_9_0_1_b16_b20
            · exact ok_root_9_0_1_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2218)
            · exact ok_root_9_0_1_b16_b22
            · exact ok_root_9_0_1_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2284)
            · exact ok_root_9_0_1_b16_b24
            · exact ok_root_9_0_1_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2318)
            · exact ok_root_9_0_1_b16_b26
            · exact ok_root_9_0_1_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2384)
            · exact ok_root_9_0_1_b16_b28
            · exact ok_root_9_0_1_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2449)
            · exact ok_root_9_0_1_b16_b30
            · exact ok_root_9_0_1_b16_b31

private theorem ok_root_9_0_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_4.l T3_9.l T4_0.l T5_1.r suffix2482 = some suffix2570 := by decide +kernel

private theorem ok_root_9_0_1_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.r.l T5_1.l.l suffix2571 = some suffix2588 := by decide +kernel

private theorem ok_root_9_0_1_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.r.l T5_1.l.r suffix2588 = some suffix2607 := by decide +kernel

private theorem ok_root_9_0_1_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.r.r T5_1.l.l suffix2607 = some suffix2608 := by decide +kernel

private theorem ok_root_9_0_1_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.r.r T5_1.l.r suffix2608 = some suffix2609 := by decide +kernel

private theorem ok_root_9_0_1_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.r.l T5_1.l.l suffix2609 = some suffix2632 := by decide +kernel

private theorem ok_root_9_0_1_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.r.l T5_1.l.r suffix2632 = some suffix2660 := by decide +kernel

private theorem ok_root_9_0_1_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.r.r T5_1.l.l suffix2660 = some suffix2661 := by decide +kernel

private theorem ok_root_9_0_1_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.r.r T5_1.l.r suffix2661 = some suffix2662 := by decide +kernel

private theorem ok_root_9_0_1_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.r.l T5_1.l.l suffix2662 = some suffix2663 := by decide +kernel

private theorem ok_root_9_0_1_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.r.l T5_1.l.r suffix2663 = some suffix2664 := by decide +kernel

private theorem ok_root_9_0_1_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.r.r T5_1.l.l suffix2664 = some suffix2664 := by decide +kernel

private theorem ok_root_9_0_1_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.r.r T5_1.l.r suffix2664 = some suffix2664 := by decide +kernel

private theorem ok_root_9_0_1_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.r.l T5_1.l.l suffix2664 = some suffix2665 := by decide +kernel

private theorem ok_root_9_0_1_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.r.l T5_1.l.r suffix2665 = some suffix2666 := by decide +kernel

private theorem ok_root_9_0_1_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.r.r T5_1.l.l suffix2666 = some suffix2667 := by decide +kernel

private theorem ok_root_9_0_1_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.r.r T5_1.l.r suffix2667 = some suffix2668 := by decide +kernel

private theorem ok_root_9_0_1_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.r.l T5_1.l.l suffix2668 = some suffix2700 := by decide +kernel

private theorem ok_root_9_0_1_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.r.l T5_1.l.r suffix2700 = some suffix2733 := by decide +kernel

private theorem ok_root_9_0_1_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.r.r T5_1.l.l suffix2733 = some suffix2734 := by decide +kernel

private theorem ok_root_9_0_1_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.r.r T5_1.l.r suffix2734 = some suffix2741 := by decide +kernel

private theorem ok_root_9_0_1_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.r.l T5_1.l.l suffix2741 = some suffix2774 := by decide +kernel

private theorem ok_root_9_0_1_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.r.l T5_1.l.r suffix2774 = some suffix2807 := by decide +kernel

private theorem ok_root_9_0_1_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.r.r T5_1.l.l suffix2807 = some suffix2820 := by decide +kernel

private theorem ok_root_9_0_1_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.r.r T5_1.l.r suffix2820 = some suffix2840 := by decide +kernel

private theorem ok_root_9_0_1_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.r.l T5_1.l.l suffix2840 = some suffix2841 := by decide +kernel

private theorem ok_root_9_0_1_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.r.l T5_1.l.r suffix2841 = some suffix2864 := by decide +kernel

private theorem ok_root_9_0_1_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.r.r T5_1.l.l suffix2864 = some suffix2865 := by decide +kernel

private theorem ok_root_9_0_1_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.r.r T5_1.l.r suffix2865 = some suffix2866 := by decide +kernel

private theorem ok_root_9_0_1_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.r.l T5_1.l.l suffix2866 = some suffix2898 := by decide +kernel

private theorem ok_root_9_0_1_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.r.l T5_1.l.r suffix2898 = some suffix2931 := by decide +kernel

private theorem ok_root_9_0_1_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.r.r T5_1.l.l suffix2931 = some suffix2937 := by decide +kernel

private theorem ok_root_9_0_1_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.r.r T5_1.l.r suffix2937 = some suffix2954 := by decide +kernel

private theorem ok_root_9_0_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_4.l T3_9.l T4_0.r T5_1.l suffix2570 = some suffix2954 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_4.l T3_9.l T4_0.r T5_1.l suffix2571 = some suffix2954
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2668)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2609)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2588)
            · exact ok_root_9_0_1_b18_b0
            · exact ok_root_9_0_1_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2608)
            · exact ok_root_9_0_1_b18_b2
            · exact ok_root_9_0_1_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
            · exact ok_root_9_0_1_b18_b4
            · exact ok_root_9_0_1_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
            · exact ok_root_9_0_1_b18_b6
            · exact ok_root_9_0_1_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2664)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2663)
            · exact ok_root_9_0_1_b18_b8
            · exact ok_root_9_0_1_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2664)
            · exact ok_root_9_0_1_b18_b10
            · exact ok_root_9_0_1_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2665)
            · exact ok_root_9_0_1_b18_b12
            · exact ok_root_9_0_1_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2667)
            · exact ok_root_9_0_1_b18_b14
            · exact ok_root_9_0_1_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
            · exact ok_root_9_0_1_b18_b16
            · exact ok_root_9_0_1_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2734)
            · exact ok_root_9_0_1_b18_b18
            · exact ok_root_9_0_1_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2774)
            · exact ok_root_9_0_1_b18_b20
            · exact ok_root_9_0_1_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
            · exact ok_root_9_0_1_b18_b22
            · exact ok_root_9_0_1_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
            · exact ok_root_9_0_1_b18_b24
            · exact ok_root_9_0_1_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
            · exact ok_root_9_0_1_b18_b26
            · exact ok_root_9_0_1_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2898)
            · exact ok_root_9_0_1_b18_b28
            · exact ok_root_9_0_1_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2937)
            · exact ok_root_9_0_1_b18_b30
            · exact ok_root_9_0_1_b18_b31

private theorem ok_root_9_0_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_4.l T3_9.l T4_0.r T5_1.r suffix2954 = some suffix3072 := by decide +kernel

private theorem ok_root_9_0_1_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.r.l T4_0.l.l T5_1.l.l suffix3073 = some suffix3074 := by decide +kernel

private theorem ok_root_9_0_1_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.r.l T4_0.l.l T5_1.l.r suffix3074 = some suffix3075 := by decide +kernel

private theorem ok_root_9_0_1_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.r.l T4_0.l.r T5_1.l.l suffix3075 = some suffix3096 := by decide +kernel

private theorem ok_root_9_0_1_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.r.l T4_0.l.r T5_1.l.r suffix3096 = some suffix3097 := by decide +kernel

private theorem ok_root_9_0_1_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.r.r T4_0.l.l T5_1.l.l suffix3097 = some suffix3098 := by decide +kernel

private theorem ok_root_9_0_1_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.r.r T4_0.l.l T5_1.l.r suffix3098 = some suffix3098 := by decide +kernel

private theorem ok_root_9_0_1_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.r.r T4_0.l.r T5_1.l.l suffix3098 = some suffix3099 := by decide +kernel

private theorem ok_root_9_0_1_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.r.r T4_0.l.r T5_1.l.r suffix3099 = some suffix3100 := by decide +kernel

private theorem ok_root_9_0_1_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.r.l T4_0.l.l T5_1.l.l suffix3100 = some suffix3101 := by decide +kernel

private theorem ok_root_9_0_1_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.r.l T4_0.l.l T5_1.l.r suffix3101 = some suffix3102 := by decide +kernel

private theorem ok_root_9_0_1_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.r.l T4_0.l.r T5_1.l.l suffix3102 = some suffix3103 := by decide +kernel

private theorem ok_root_9_0_1_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.r.l T4_0.l.r T5_1.l.r suffix3103 = some suffix3104 := by decide +kernel

private theorem ok_root_9_0_1_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.r.r T4_0.l.l T5_1.l.l suffix3104 = some suffix3104 := by decide +kernel

private theorem ok_root_9_0_1_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.r.r T4_0.l.l T5_1.l.r suffix3104 = some suffix3104 := by decide +kernel

private theorem ok_root_9_0_1_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.r.r T4_0.l.r T5_1.l.l suffix3104 = some suffix3105 := by decide +kernel

private theorem ok_root_9_0_1_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.r.r T4_0.l.r T5_1.l.r suffix3105 = some suffix3106 := by decide +kernel

private theorem ok_root_9_0_1_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.r.l T4_0.l.l T5_1.l.l suffix3106 = some suffix3139 := by decide +kernel

private theorem ok_root_9_0_1_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.r.l T4_0.l.l T5_1.l.r suffix3139 = some suffix3157 := by decide +kernel

private theorem ok_root_9_0_1_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.r.l T4_0.l.r T5_1.l.l suffix3157 = some suffix3190 := by decide +kernel

private theorem ok_root_9_0_1_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.r.l T4_0.l.r T5_1.l.r suffix3190 = some suffix3222 := by decide +kernel

private theorem ok_root_9_0_1_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.r.r T4_0.l.l T5_1.l.l suffix3222 = some suffix3223 := by decide +kernel

private theorem ok_root_9_0_1_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.r.r T4_0.l.l T5_1.l.r suffix3223 = some suffix3224 := by decide +kernel

private theorem ok_root_9_0_1_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.r.r T4_0.l.r T5_1.l.l suffix3224 = some suffix3225 := by decide +kernel

private theorem ok_root_9_0_1_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.r.r T4_0.l.r T5_1.l.r suffix3225 = some suffix3235 := by decide +kernel

private theorem ok_root_9_0_1_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.r.l T4_0.l.l T5_1.l.l suffix3235 = some suffix3266 := by decide +kernel

private theorem ok_root_9_0_1_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.r.l T4_0.l.l T5_1.l.r suffix3266 = some suffix3289 := by decide +kernel

private theorem ok_root_9_0_1_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.r.l T4_0.l.r T5_1.l.l suffix3289 = some suffix3322 := by decide +kernel

private theorem ok_root_9_0_1_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.r.l T4_0.l.r T5_1.l.r suffix3322 = some suffix3355 := by decide +kernel

private theorem ok_root_9_0_1_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.r.r T4_0.l.l T5_1.l.l suffix3355 = some suffix3356 := by decide +kernel

private theorem ok_root_9_0_1_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.r.r T4_0.l.l T5_1.l.r suffix3356 = some suffix3357 := by decide +kernel

private theorem ok_root_9_0_1_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.r.r T4_0.l.r T5_1.l.l suffix3357 = some suffix3374 := by decide +kernel

private theorem ok_root_9_0_1_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.r.r T4_0.l.r T5_1.l.r suffix3374 = some suffix3390 := by decide +kernel

private theorem ok_root_9_0_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_4.l T3_9.r T4_0.l T5_1.l suffix3072 = some suffix3390 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_4.l T3_9.r T4_0.l T5_1.l suffix3073 = some suffix3390
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3106)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3100)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3097)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3074)
            · exact ok_root_9_0_1_b20_b0
            · exact ok_root_9_0_1_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3096)
            · exact ok_root_9_0_1_b20_b2
            · exact ok_root_9_0_1_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3098)
            · exact ok_root_9_0_1_b20_b4
            · exact ok_root_9_0_1_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3099)
            · exact ok_root_9_0_1_b20_b6
            · exact ok_root_9_0_1_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3101)
            · exact ok_root_9_0_1_b20_b8
            · exact ok_root_9_0_1_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3103)
            · exact ok_root_9_0_1_b20_b10
            · exact ok_root_9_0_1_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
            · exact ok_root_9_0_1_b20_b12
            · exact ok_root_9_0_1_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3105)
            · exact ok_root_9_0_1_b20_b14
            · exact ok_root_9_0_1_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3139)
            · exact ok_root_9_0_1_b20_b16
            · exact ok_root_9_0_1_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3190)
            · exact ok_root_9_0_1_b20_b18
            · exact ok_root_9_0_1_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3223)
            · exact ok_root_9_0_1_b20_b20
            · exact ok_root_9_0_1_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
            · exact ok_root_9_0_1_b20_b22
            · exact ok_root_9_0_1_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3355)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3266)
            · exact ok_root_9_0_1_b20_b24
            · exact ok_root_9_0_1_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_9_0_1_b20_b26
            · exact ok_root_9_0_1_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3356)
            · exact ok_root_9_0_1_b20_b28
            · exact ok_root_9_0_1_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
            · exact ok_root_9_0_1_b20_b30
            · exact ok_root_9_0_1_b20_b31

private theorem ok_root_9_0_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_4.l T3_9.r T4_0.l T5_1.r suffix3390 = some suffix3412 := by decide +kernel

private theorem ok_root_9_0_1_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.l suffix3413 = some suffix3424 := by decide +kernel

private theorem ok_root_9_0_1_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.r suffix3424 = some suffix3444 := by decide +kernel

private theorem ok_root_9_0_1_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.l suffix3444 = some suffix3445 := by decide +kernel

private theorem ok_root_9_0_1_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.r suffix3445 = some suffix3446 := by decide +kernel

private theorem ok_root_9_0_1_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.l suffix3446 = some suffix3447 := by decide +kernel

private theorem ok_root_9_0_1_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.r suffix3447 = some suffix3448 := by decide +kernel

private theorem ok_root_9_0_1_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.l suffix3448 = some suffix3448 := by decide +kernel

private theorem ok_root_9_0_1_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.r suffix3448 = some suffix3449 := by decide +kernel

private theorem ok_root_9_0_1_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.l suffix3449 = some suffix3450 := by decide +kernel

private theorem ok_root_9_0_1_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.r suffix3450 = some suffix3451 := by decide +kernel

private theorem ok_root_9_0_1_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.l suffix3451 = some suffix3452 := by decide +kernel

private theorem ok_root_9_0_1_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.r suffix3452 = some suffix3453 := by decide +kernel

private theorem ok_root_9_0_1_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.l suffix3453 = some suffix3454 := by decide +kernel

private theorem ok_root_9_0_1_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.r suffix3454 = some suffix3455 := by decide +kernel

private theorem ok_root_9_0_1_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.l suffix3455 = some suffix3455 := by decide +kernel

private theorem ok_root_9_0_1_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.r suffix3455 = some suffix3456 := by decide +kernel

private theorem ok_root_9_0_1_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.l suffix3456 = some suffix3488 := by decide +kernel

private theorem ok_root_9_0_1_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.r suffix3488 = some suffix3521 := by decide +kernel

private theorem ok_root_9_0_1_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.l suffix3521 = some suffix3530 := by decide +kernel

private theorem ok_root_9_0_1_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.r suffix3530 = some suffix3552 := by decide +kernel

private theorem ok_root_9_0_1_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.l suffix3552 = some suffix3559 := by decide +kernel

private theorem ok_root_9_0_1_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.r suffix3559 = some suffix3574 := by decide +kernel

private theorem ok_root_9_0_1_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.l suffix3574 = some suffix3575 := by decide +kernel

private theorem ok_root_9_0_1_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.r suffix3575 = some suffix3576 := by decide +kernel

private theorem ok_root_9_0_1_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.l suffix3576 = some suffix3609 := by decide +kernel

private theorem ok_root_9_0_1_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.r suffix3609 = some suffix3642 := by decide +kernel

private theorem ok_root_9_0_1_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.l suffix3642 = some suffix3653 := by decide +kernel

private theorem ok_root_9_0_1_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.r suffix3653 = some suffix3678 := by decide +kernel

private theorem ok_root_9_0_1_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.l suffix3678 = some suffix3694 := by decide +kernel

private theorem ok_root_9_0_1_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.r suffix3694 = some suffix3719 := by decide +kernel

private theorem ok_root_9_0_1_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.l suffix3719 = some suffix3720 := by decide +kernel

private theorem ok_root_9_0_1_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.r suffix3720 = some suffix3721 := by decide +kernel

private theorem ok_root_9_0_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_4.l T3_9.r T4_0.r T5_1.l suffix3412 = some suffix3721 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_4.l T3_9.r T4_0.r T5_1.l suffix3413 = some suffix3721
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3456)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3449)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3446)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3424)
            · exact ok_root_9_0_1_b22_b0
            · exact ok_root_9_0_1_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3445)
            · exact ok_root_9_0_1_b22_b2
            · exact ok_root_9_0_1_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3447)
            · exact ok_root_9_0_1_b22_b4
            · exact ok_root_9_0_1_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3448)
            · exact ok_root_9_0_1_b22_b6
            · exact ok_root_9_0_1_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3453)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3450)
            · exact ok_root_9_0_1_b22_b8
            · exact ok_root_9_0_1_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3452)
            · exact ok_root_9_0_1_b22_b10
            · exact ok_root_9_0_1_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3454)
            · exact ok_root_9_0_1_b22_b12
            · exact ok_root_9_0_1_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3455)
            · exact ok_root_9_0_1_b22_b14
            · exact ok_root_9_0_1_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3488)
            · exact ok_root_9_0_1_b22_b16
            · exact ok_root_9_0_1_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3530)
            · exact ok_root_9_0_1_b22_b18
            · exact ok_root_9_0_1_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3559)
            · exact ok_root_9_0_1_b22_b20
            · exact ok_root_9_0_1_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3575)
            · exact ok_root_9_0_1_b22_b22
            · exact ok_root_9_0_1_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3678)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3609)
            · exact ok_root_9_0_1_b22_b24
            · exact ok_root_9_0_1_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
            · exact ok_root_9_0_1_b22_b26
            · exact ok_root_9_0_1_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3694)
            · exact ok_root_9_0_1_b22_b28
            · exact ok_root_9_0_1_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3720)
            · exact ok_root_9_0_1_b22_b30
            · exact ok_root_9_0_1_b22_b31

private theorem ok_root_9_0_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_4.l T3_9.r T4_0.r T5_1.r suffix3721 = some suffix3843 := by decide +kernel

private theorem ok_root_9_0_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_4.r T3_9.l T4_0.l T5_1.l suffix3843 = some suffix3887 := by decide +kernel

private theorem ok_root_9_0_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_4.r T3_9.l T4_0.l T5_1.r suffix3887 = some suffix3888 := by decide +kernel

private theorem ok_root_9_0_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_4.r T3_9.l T4_0.r T5_1.l suffix3888 = some suffix3899 := by decide +kernel

private theorem ok_root_9_0_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_4.r T3_9.l T4_0.r T5_1.r suffix3899 = some suffix3900 := by decide +kernel

private theorem ok_root_9_0_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_4.r T3_9.r T4_0.l T5_1.l suffix3900 = some suffix3941 := by decide +kernel

private theorem ok_root_9_0_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_4.r T3_9.r T4_0.l T5_1.r suffix3941 = some suffix3945 := by decide +kernel

private theorem ok_root_9_0_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_4.r T3_9.r T4_0.r T5_1.l suffix3945 = some suffix4015 := by decide +kernel

private theorem ok_root_9_0_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_4.r T3_9.r T4_0.r T5_1.r suffix4015 = some suffix4028 := by decide +kernel

private theorem ok_root_9_0_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_9.v).add T4_0.v).add T5_1.v) T1_8 T2_4 T3_9 T4_0 T5_1 suffix1738 = some suffix4028 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_4 T3_9 T4_0 T5_1 suffix1739 = some suffix4028
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1750)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1747)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1740)
            · exact ok_root_9_0_1_b0
            · exact ok_root_9_0_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1742)
            · exact ok_root_9_0_1_b2
            · exact ok_root_9_0_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1744)
            · exact ok_root_9_0_1_b4
            · exact ok_root_9_0_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1746)
            · exact ok_root_9_0_1_b6
            · exact ok_root_9_0_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1748)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1748)
            · exact ok_root_9_0_1_b8
            · exact ok_root_9_0_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1748)
            · exact ok_root_9_0_1_b10
            · exact ok_root_9_0_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1748)
            · exact ok_root_9_0_1_b12
            · exact ok_root_9_0_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1749)
            · exact ok_root_9_0_1_b14
            · exact ok_root_9_0_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3843)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3072)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2482)
            · exact ok_root_9_0_1_b16
            · exact ok_root_9_0_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2954)
            · exact ok_root_9_0_1_b18
            · exact ok_root_9_0_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3390)
            · exact ok_root_9_0_1_b20
            · exact ok_root_9_0_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3721)
            · exact ok_root_9_0_1_b22
            · exact ok_root_9_0_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3900)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
            · exact ok_root_9_0_1_b24
            · exact ok_root_9_0_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3899)
            · exact ok_root_9_0_1_b26
            · exact ok_root_9_0_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3941)
            · exact ok_root_9_0_1_b28
            · exact ok_root_9_0_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4015)
            · exact ok_root_9_0_1_b30
            · exact ok_root_9_0_1_b31

private theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix4028 = some suffix4035 := by decide +kernel

private theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix4035 = some suffix4035 := by decide +kernel

private theorem ok_root_9_0_4 : run_root_9_0 T5_4 suffix4035 = some suffix4035 := by decide +kernel

private theorem ok_root_9_0_5 : run_root_9_0 T5_5 suffix4035 = some suffix4035 := by decide +kernel

private theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix4035 = some suffix4035 := by decide +kernel

private theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix4035 = some suffix4035 := by decide +kernel

private theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix4035 = some suffix4035 := by decide +kernel

private theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix4035 = some suffix4035 := by decide +kernel

private theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix4035 = some suffix4035 := by decide +kernel

private theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix4035 = some suffix4036 := by decide +kernel

private theorem ok_root_9_0 : run_root_9 T4_0 suffix1165 = some suffix4036 := by
  have h12 : allH [] run_root_9_0 suffix4036 = some suffix4036 := rfl
  have h11 := prepend (f := run_root_9_0) ok_root_9_0_11 h12
  have h10 := prepend (f := run_root_9_0) ok_root_9_0_10 h11
  have h9 := prepend (f := run_root_9_0) ok_root_9_0_9 h10
  have h8 := prepend (f := run_root_9_0) ok_root_9_0_8 h9
  have h7 := prepend (f := run_root_9_0) ok_root_9_0_7 h8
  have h6 := prepend (f := run_root_9_0) ok_root_9_0_6 h7
  have h5 := prepend (f := run_root_9_0) ok_root_9_0_5 h6
  have h4 := prepend (f := run_root_9_0) ok_root_9_0_4 h5
  have h3 := prepend (f := run_root_9_0) ok_root_9_0_3 h4
  have h2 := prepend (f := run_root_9_0) ok_root_9_0_2 h3
  have h1 := prepend (f := run_root_9_0) ok_root_9_0_1 h2
  have h0 := prepend (f := run_root_9_0) ok_root_9_0_0 h1
  exact h0

private theorem ok_root_9_1 : run_root_9 T4_1 suffix4036 = some suffix4073 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix4073 = some suffix4073 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix4073 = some suffix4073 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix4073 = some suffix4073 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix4073 = some suffix4073 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix4073 = some suffix4073 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix4073 = some suffix4073 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix4073 = some suffix4073 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix4073 = some suffix4073 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix4073 = some suffix4075 := by decide +kernel

private noncomputable def run_root_9_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_9.v).add T4_11.v).add v.v) T1_8 T2_4 T3_9 T4_11 v

private theorem ok_root_9_11_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.l T4_11.l T5_0.l suffix4076 = some suffix4076 := by decide +kernel

private theorem ok_root_9_11_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.l T4_11.l T5_0.r suffix4076 = some suffix4076 := by decide +kernel

private theorem ok_root_9_11_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.l T4_11.r T5_0.l suffix4076 = some suffix4077 := by decide +kernel

private theorem ok_root_9_11_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.l T4_11.r T5_0.r suffix4077 = some suffix4078 := by decide +kernel

private theorem ok_root_9_11_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.r T4_11.l T5_0.l suffix4078 = some suffix4078 := by decide +kernel

private theorem ok_root_9_11_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.r T4_11.l T5_0.r suffix4078 = some suffix4078 := by decide +kernel

private theorem ok_root_9_11_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.r T4_11.r T5_0.l suffix4078 = some suffix4078 := by decide +kernel

private theorem ok_root_9_11_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.r T4_11.r T5_0.r suffix4078 = some suffix4079 := by decide +kernel

private theorem ok_root_9_11_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.l T4_11.l T5_0.l suffix4079 = some suffix4079 := by decide +kernel

private theorem ok_root_9_11_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.l T4_11.l T5_0.r suffix4079 = some suffix4079 := by decide +kernel

private theorem ok_root_9_11_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.l T4_11.r T5_0.l suffix4079 = some suffix4079 := by decide +kernel

private theorem ok_root_9_11_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.l T4_11.r T5_0.r suffix4079 = some suffix4079 := by decide +kernel

private theorem ok_root_9_11_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.r T4_11.l T5_0.l suffix4079 = some suffix4079 := by decide +kernel

private theorem ok_root_9_11_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.r T4_11.l T5_0.r suffix4079 = some suffix4079 := by decide +kernel

private theorem ok_root_9_11_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.r T4_11.r T5_0.l suffix4079 = some suffix4079 := by decide +kernel

private theorem ok_root_9_11_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.r T4_11.r T5_0.r suffix4079 = some suffix4079 := by decide +kernel

private theorem ok_root_9_11_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.l T4_11.l T5_0.l suffix4079 = some suffix4080 := by decide +kernel

private theorem ok_root_9_11_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.l T4_11.l T5_0.r suffix4080 = some suffix4090 := by decide +kernel

private theorem ok_root_9_11_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.l T4_11.r T5_0.l suffix4090 = some suffix4105 := by decide +kernel

private theorem ok_root_9_11_0_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.l suffix4106 = some suffix4107 := by decide +kernel

private theorem ok_root_9_11_0_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.r suffix4107 = some suffix4108 := by decide +kernel

private theorem ok_root_9_11_0_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.l suffix4108 = some suffix4109 := by decide +kernel

private theorem ok_root_9_11_0_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.r suffix4109 = some suffix4110 := by decide +kernel

private theorem ok_root_9_11_0_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.l suffix4110 = some suffix4111 := by decide +kernel

private theorem ok_root_9_11_0_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.r suffix4111 = some suffix4112 := by decide +kernel

private theorem ok_root_9_11_0_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.l suffix4112 = some suffix4113 := by decide +kernel

private theorem ok_root_9_11_0_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.r suffix4113 = some suffix4114 := by decide +kernel

private theorem ok_root_9_11_0_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.l suffix4114 = some suffix4115 := by decide +kernel

private theorem ok_root_9_11_0_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.r suffix4115 = some suffix4116 := by decide +kernel

private theorem ok_root_9_11_0_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.l suffix4116 = some suffix4117 := by decide +kernel

private theorem ok_root_9_11_0_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.r suffix4117 = some suffix4118 := by decide +kernel

private theorem ok_root_9_11_0_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.l suffix4118 = some suffix4119 := by decide +kernel

private theorem ok_root_9_11_0_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.r suffix4119 = some suffix4120 := by decide +kernel

private theorem ok_root_9_11_0_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.l suffix4120 = some suffix4121 := by decide +kernel

private theorem ok_root_9_11_0_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.r suffix4121 = some suffix4122 := by decide +kernel

private theorem ok_root_9_11_0_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.l suffix4122 = some suffix4155 := by decide +kernel

private theorem ok_root_9_11_0_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.r suffix4155 = some suffix4188 := by decide +kernel

private theorem ok_root_9_11_0_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.l suffix4188 = some suffix4221 := by decide +kernel

private theorem ok_root_9_11_0_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.r suffix4221 = some suffix4254 := by decide +kernel

private theorem ok_root_9_11_0_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.l suffix4254 = some suffix4255 := by decide +kernel

private theorem ok_root_9_11_0_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.r suffix4255 = some suffix4256 := by decide +kernel

private theorem ok_root_9_11_0_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.l suffix4256 = some suffix4257 := by decide +kernel

private theorem ok_root_9_11_0_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.r suffix4257 = some suffix4290 := by decide +kernel

private theorem ok_root_9_11_0_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.l suffix4290 = some suffix4315 := by decide +kernel

private theorem ok_root_9_11_0_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.r suffix4315 = some suffix4344 := by decide +kernel

private theorem ok_root_9_11_0_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.l suffix4344 = some suffix4376 := by decide +kernel

private theorem ok_root_9_11_0_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.r suffix4376 = some suffix4409 := by decide +kernel

private theorem ok_root_9_11_0_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.l suffix4409 = some suffix4410 := by decide +kernel

private theorem ok_root_9_11_0_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.r suffix4410 = some suffix4411 := by decide +kernel

private theorem ok_root_9_11_0_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.l suffix4411 = some suffix4412 := by decide +kernel

private theorem ok_root_9_11_0_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.r suffix4412 = some suffix4444 := by decide +kernel

private theorem ok_root_9_11_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.l T4_11.r T5_0.r suffix4105 = some suffix4444 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_4.l T3_9.l T4_11.r T5_0.r suffix4106 = some suffix4444
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4122)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4114)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4110)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4107)
            · exact ok_root_9_11_0_b19_b0
            · exact ok_root_9_11_0_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4109)
            · exact ok_root_9_11_0_b19_b2
            · exact ok_root_9_11_0_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4111)
            · exact ok_root_9_11_0_b19_b4
            · exact ok_root_9_11_0_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4113)
            · exact ok_root_9_11_0_b19_b6
            · exact ok_root_9_11_0_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4115)
            · exact ok_root_9_11_0_b19_b8
            · exact ok_root_9_11_0_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
            · exact ok_root_9_11_0_b19_b10
            · exact ok_root_9_11_0_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4119)
            · exact ok_root_9_11_0_b19_b12
            · exact ok_root_9_11_0_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4121)
            · exact ok_root_9_11_0_b19_b14
            · exact ok_root_9_11_0_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4290)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4155)
            · exact ok_root_9_11_0_b19_b16
            · exact ok_root_9_11_0_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4221)
            · exact ok_root_9_11_0_b19_b18
            · exact ok_root_9_11_0_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_9_11_0_b19_b20
            · exact ok_root_9_11_0_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4257)
            · exact ok_root_9_11_0_b19_b22
            · exact ok_root_9_11_0_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4315)
            · exact ok_root_9_11_0_b19_b24
            · exact ok_root_9_11_0_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4376)
            · exact ok_root_9_11_0_b19_b26
            · exact ok_root_9_11_0_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4410)
            · exact ok_root_9_11_0_b19_b28
            · exact ok_root_9_11_0_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4412)
            · exact ok_root_9_11_0_b19_b30
            · exact ok_root_9_11_0_b19_b31

private theorem ok_root_9_11_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.r T4_11.l T5_0.l suffix4444 = some suffix4444 := by decide +kernel

private theorem ok_root_9_11_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.r T4_11.l T5_0.r suffix4444 = some suffix4445 := by decide +kernel

private theorem ok_root_9_11_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.r T4_11.r T5_0.l suffix4445 = some suffix4446 := by decide +kernel

private theorem ok_root_9_11_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.r T4_11.r T5_0.r suffix4446 = some suffix4457 := by decide +kernel

private theorem ok_root_9_11_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.r T3_9.l T4_11.l T5_0.l suffix4457 = some suffix4458 := by decide +kernel

private theorem ok_root_9_11_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.r T3_9.l T4_11.l T5_0.r suffix4458 = some suffix4459 := by decide +kernel

private theorem ok_root_9_11_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.r T3_9.l T4_11.r T5_0.l suffix4459 = some suffix4460 := by decide +kernel

private theorem ok_root_9_11_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.r T3_9.l T4_11.r T5_0.r suffix4460 = some suffix4470 := by decide +kernel

private theorem ok_root_9_11_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.r T3_9.r T4_11.l T5_0.l suffix4470 = some suffix4470 := by decide +kernel

private theorem ok_root_9_11_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.r T3_9.r T4_11.l T5_0.r suffix4470 = some suffix4470 := by decide +kernel

private theorem ok_root_9_11_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.r T3_9.r T4_11.r T5_0.l suffix4470 = some suffix4471 := by decide +kernel

private theorem ok_root_9_11_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.r T3_9.r T4_11.r T5_0.r suffix4471 = some suffix4474 := by decide +kernel

private theorem ok_root_9_11_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_9.v).add T4_11.v).add T5_0.v) T1_8 T2_4 T3_9 T4_11 T5_0 suffix4075 = some suffix4474 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_4 T3_9 T4_11 T5_0 suffix4076 = some suffix4474
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
            · exact ok_root_9_11_0_b0
            · exact ok_root_9_11_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4077)
            · exact ok_root_9_11_0_b2
            · exact ok_root_9_11_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
            · exact ok_root_9_11_0_b4
            · exact ok_root_9_11_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
            · exact ok_root_9_11_0_b6
            · exact ok_root_9_11_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
            · exact ok_root_9_11_0_b8
            · exact ok_root_9_11_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
            · exact ok_root_9_11_0_b10
            · exact ok_root_9_11_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
            · exact ok_root_9_11_0_b12
            · exact ok_root_9_11_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
            · exact ok_root_9_11_0_b14
            · exact ok_root_9_11_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4457)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4444)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4080)
            · exact ok_root_9_11_0_b16
            · exact ok_root_9_11_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4105)
            · exact ok_root_9_11_0_b18
            · exact ok_root_9_11_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4444)
            · exact ok_root_9_11_0_b20
            · exact ok_root_9_11_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4446)
            · exact ok_root_9_11_0_b22
            · exact ok_root_9_11_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4458)
            · exact ok_root_9_11_0_b24
            · exact ok_root_9_11_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4460)
            · exact ok_root_9_11_0_b26
            · exact ok_root_9_11_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4470)
            · exact ok_root_9_11_0_b28
            · exact ok_root_9_11_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4471)
            · exact ok_root_9_11_0_b30
            · exact ok_root_9_11_0_b31

private theorem ok_root_9_11_1 : run_root_9_11 T5_1 suffix4474 = some suffix4682 := by decide +kernel

private theorem ok_root_9_11_2 : run_root_9_11 T5_2 suffix4682 = some suffix4683 := by decide +kernel

private theorem ok_root_9_11_3 : run_root_9_11 T5_3 suffix4683 = some suffix4683 := by decide +kernel

private theorem ok_root_9_11_4 : run_root_9_11 T5_4 suffix4683 = some suffix4683 := by decide +kernel

private theorem ok_root_9_11_5 : run_root_9_11 T5_5 suffix4683 = some suffix4683 := by decide +kernel

private theorem ok_root_9_11_6 : run_root_9_11 T5_6 suffix4683 = some suffix4683 := by decide +kernel

private theorem ok_root_9_11_7 : run_root_9_11 T5_7 suffix4683 = some suffix4683 := by decide +kernel

private theorem ok_root_9_11_8 : run_root_9_11 T5_8 suffix4683 = some suffix4684 := by decide +kernel

private theorem ok_root_9_11_9 : run_root_9_11 T5_9 suffix4684 = some suffix4685 := by decide +kernel

private theorem ok_root_9_11_10 : run_root_9_11 T5_10 suffix4685 = some suffix4686 := by decide +kernel

private theorem ok_root_9_11_11 : run_root_9_11 T5_11 suffix4686 = some suffix4689 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix4075 = some suffix4689 := by
  have h12 : allH [] run_root_9_11 suffix4689 = some suffix4689 := rfl
  have h11 := prepend (f := run_root_9_11) ok_root_9_11_11 h12
  have h10 := prepend (f := run_root_9_11) ok_root_9_11_10 h11
  have h9 := prepend (f := run_root_9_11) ok_root_9_11_9 h10
  have h8 := prepend (f := run_root_9_11) ok_root_9_11_8 h9
  have h7 := prepend (f := run_root_9_11) ok_root_9_11_7 h8
  have h6 := prepend (f := run_root_9_11) ok_root_9_11_6 h7
  have h5 := prepend (f := run_root_9_11) ok_root_9_11_5 h6
  have h4 := prepend (f := run_root_9_11) ok_root_9_11_4 h5
  have h3 := prepend (f := run_root_9_11) ok_root_9_11_3 h4
  have h2 := prepend (f := run_root_9_11) ok_root_9_11_2 h3
  have h1 := prepend (f := run_root_9_11) ok_root_9_11_1 h2
  have h0 := prepend (f := run_root_9_11) ok_root_9_11_0 h1
  exact h0

private theorem ok_root_9 : run_root T3_9 suffix1165 = some suffix4689 := by
  have h12 : allH [] run_root_9 suffix4689 = some suffix4689 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix4689 = some suffix4739 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4739 = some suffix4744 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_4.v) T1_8 T2_4 L3 L4 L5 suffix0 = some suffix4744 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_04

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_8_4 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_4 L3 L4 L5 hs_8_4 = true := by
  rw [Replay08_04.original]
  exact Replay08_04.checked
#print axioms sub2_8_4
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_8_4 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
