import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell04_00
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_0.v).add v.v) T1_4 T2_0 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix19 = some suffix120 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix120 = some suffix149 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix149 = some suffix196 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix196 = some suffix367 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix367 = some suffix391 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix391 = some suffix396 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix396 = some suffix407 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_0.v).add T3_8.v).add v.v) T1_4 T2_0 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix407 = some suffix407 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix407 = some suffix407 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix407 = some suffix407 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix407 = some suffix407 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix407 = some suffix407 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix407 = some suffix407 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix407 = some suffix415 := by decide +kernel

private noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_8.v).add T4_7.v).add v.v) T1_4 T2_0 T3_8 T4_7 v

private theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_8_7_4 : run_root_8_7 T5_4 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_8_7_5 : run_root_8_7 T5_5 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix415 = some suffix415 := by decide +kernel

private theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix415 = some suffix419 := by decide +kernel

private theorem ok_root_8_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_8.l T4_7.l T5_8.l suffix420 = some suffix421 := by decide +kernel

private theorem ok_root_8_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_8.l T4_7.l T5_8.r suffix421 = some suffix422 := by decide +kernel

private theorem ok_root_8_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_8.l T4_7.r T5_8.l suffix422 = some suffix422 := by decide +kernel

private theorem ok_root_8_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_8.l T4_7.r T5_8.r suffix422 = some suffix423 := by decide +kernel

private theorem ok_root_8_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_8.r T4_7.l T5_8.l suffix423 = some suffix424 := by decide +kernel

private theorem ok_root_8_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_8.r T4_7.l T5_8.r suffix424 = some suffix425 := by decide +kernel

private theorem ok_root_8_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_8.r T4_7.r T5_8.l suffix425 = some suffix426 := by decide +kernel

private theorem ok_root_8_7_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_8.r T4_7.r T5_8.r suffix426 = some suffix435 := by decide +kernel

private theorem ok_root_8_7_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_8.l T4_7.l T5_8.l suffix435 = some suffix435 := by decide +kernel

private theorem ok_root_8_7_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_8.l T4_7.l T5_8.r suffix435 = some suffix435 := by decide +kernel

private theorem ok_root_8_7_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_8.l T4_7.r T5_8.l suffix435 = some suffix435 := by decide +kernel

private theorem ok_root_8_7_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_8.l T4_7.r T5_8.r suffix435 = some suffix435 := by decide +kernel

private theorem ok_root_8_7_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_8.r T4_7.l T5_8.l suffix435 = some suffix435 := by decide +kernel

private theorem ok_root_8_7_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_8.r T4_7.l T5_8.r suffix435 = some suffix435 := by decide +kernel

private theorem ok_root_8_7_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_8.r T4_7.r T5_8.l suffix435 = some suffix435 := by decide +kernel

private theorem ok_root_8_7_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_8.r T4_7.r T5_8.r suffix435 = some suffix435 := by decide +kernel

private theorem ok_root_8_7_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_8.l T4_7.l T5_8.l suffix435 = some suffix442 := by decide +kernel

private theorem ok_root_8_7_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_8.l T4_7.l T5_8.r suffix442 = some suffix451 := by decide +kernel

private theorem ok_root_8_7_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_8.l T4_7.r T5_8.l suffix451 = some suffix455 := by decide +kernel

private theorem ok_root_8_7_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_8.l T4_7.r T5_8.r suffix455 = some suffix468 := by decide +kernel

private theorem ok_root_8_7_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_8.r T4_7.l T5_8.l suffix468 = some suffix511 := by decide +kernel

private theorem ok_root_8_7_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_8.r T4_7.l T5_8.r suffix511 = some suffix634 := by decide +kernel

private theorem ok_root_8_7_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_8.r T4_7.r T5_8.l suffix634 = some suffix650 := by decide +kernel

private theorem ok_root_8_7_8_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.l suffix651 = some suffix652 := by decide +kernel

private theorem ok_root_8_7_8_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.r suffix652 = some suffix653 := by decide +kernel

private theorem ok_root_8_7_8_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.l suffix653 = some suffix654 := by decide +kernel

private theorem ok_root_8_7_8_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.r suffix654 = some suffix655 := by decide +kernel

private theorem ok_root_8_7_8_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.l suffix655 = some suffix656 := by decide +kernel

private theorem ok_root_8_7_8_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.r suffix656 = some suffix657 := by decide +kernel

private theorem ok_root_8_7_8_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.l suffix657 = some suffix658 := by decide +kernel

private theorem ok_root_8_7_8_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.r suffix658 = some suffix691 := by decide +kernel

private theorem ok_root_8_7_8_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.l suffix691 = some suffix692 := by decide +kernel

private theorem ok_root_8_7_8_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.r suffix692 = some suffix693 := by decide +kernel

private theorem ok_root_8_7_8_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.l suffix693 = some suffix693 := by decide +kernel

private theorem ok_root_8_7_8_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.r suffix693 = some suffix694 := by decide +kernel

private theorem ok_root_8_7_8_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.l suffix694 = some suffix695 := by decide +kernel

private theorem ok_root_8_7_8_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.r suffix695 = some suffix696 := by decide +kernel

private theorem ok_root_8_7_8_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.l suffix696 = some suffix697 := by decide +kernel

private theorem ok_root_8_7_8_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.r suffix697 = some suffix698 := by decide +kernel

private theorem ok_root_8_7_8_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.l suffix698 = some suffix731 := by decide +kernel

private theorem ok_root_8_7_8_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.r suffix731 = some suffix764 := by decide +kernel

private theorem ok_root_8_7_8_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.l suffix764 = some suffix795 := by decide +kernel

private theorem ok_root_8_7_8_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.r suffix795 = some suffix828 := by decide +kernel

private theorem ok_root_8_7_8_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.l suffix828 = some suffix861 := by decide +kernel

private theorem ok_root_8_7_8_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.r suffix861 = some suffix894 := by decide +kernel

private theorem ok_root_8_7_8_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.l suffix894 = some suffix927 := by decide +kernel

private theorem ok_root_8_7_8_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.r suffix927 = some suffix960 := by decide +kernel

private theorem ok_root_8_7_8_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.l suffix960 = some suffix961 := by decide +kernel

private theorem ok_root_8_7_8_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.r suffix961 = some suffix962 := by decide +kernel

private theorem ok_root_8_7_8_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.l suffix962 = some suffix963 := by decide +kernel

private theorem ok_root_8_7_8_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.r suffix963 = some suffix964 := by decide +kernel

private theorem ok_root_8_7_8_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.l suffix964 = some suffix965 := by decide +kernel

private theorem ok_root_8_7_8_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.r suffix965 = some suffix966 := by decide +kernel

private theorem ok_root_8_7_8_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.l suffix966 = some suffix967 := by decide +kernel

private theorem ok_root_8_7_8_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.r suffix967 = some suffix999 := by decide +kernel

private theorem ok_root_8_7_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_8.r T4_7.r T5_8.r suffix650 = some suffix999 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_0.l T3_8.r T4_7.r T5_8.r suffix651 = some suffix999
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix698)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
            · exact ok_root_8_7_8_b23_b0
            · exact ok_root_8_7_8_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
            · exact ok_root_8_7_8_b23_b2
            · exact ok_root_8_7_8_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
            · exact ok_root_8_7_8_b23_b4
            · exact ok_root_8_7_8_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix658)
            · exact ok_root_8_7_8_b23_b6
            · exact ok_root_8_7_8_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
            · exact ok_root_8_7_8_b23_b8
            · exact ok_root_8_7_8_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_8_7_8_b23_b10
            · exact ok_root_8_7_8_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
            · exact ok_root_8_7_8_b23_b12
            · exact ok_root_8_7_8_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix697)
            · exact ok_root_8_7_8_b23_b14
            · exact ok_root_8_7_8_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix960)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix731)
            · exact ok_root_8_7_8_b23_b16
            · exact ok_root_8_7_8_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix795)
            · exact ok_root_8_7_8_b23_b18
            · exact ok_root_8_7_8_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix861)
            · exact ok_root_8_7_8_b23_b20
            · exact ok_root_8_7_8_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
            · exact ok_root_8_7_8_b23_b22
            · exact ok_root_8_7_8_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
            · exact ok_root_8_7_8_b23_b24
            · exact ok_root_8_7_8_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
            · exact ok_root_8_7_8_b23_b26
            · exact ok_root_8_7_8_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix965)
            · exact ok_root_8_7_8_b23_b28
            · exact ok_root_8_7_8_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
            · exact ok_root_8_7_8_b23_b30
            · exact ok_root_8_7_8_b23_b31

private theorem ok_root_8_7_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_8.l T4_7.l T5_8.l suffix999 = some suffix999 := by decide +kernel

private theorem ok_root_8_7_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_8.l T4_7.l T5_8.r suffix999 = some suffix999 := by decide +kernel

private theorem ok_root_8_7_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_8.l T4_7.r T5_8.l suffix999 = some suffix999 := by decide +kernel

private theorem ok_root_8_7_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_8.l T4_7.r T5_8.r suffix999 = some suffix999 := by decide +kernel

private theorem ok_root_8_7_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_8.r T4_7.l T5_8.l suffix999 = some suffix1000 := by decide +kernel

private theorem ok_root_8_7_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_8.r T4_7.l T5_8.r suffix1000 = some suffix1001 := by decide +kernel

private theorem ok_root_8_7_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_8.r T4_7.r T5_8.l suffix1001 = some suffix1002 := by decide +kernel

private theorem ok_root_8_7_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_8.r T4_7.r T5_8.r suffix1002 = some suffix1003 := by decide +kernel

private theorem ok_root_8_7_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_8.v).add T4_7.v).add T5_8.v) T1_4 T2_0 T3_8 T4_7 T5_8 suffix419 = some suffix1003 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_0 T3_8 T4_7 T5_8 suffix420 = some suffix1003
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
            · exact ok_root_8_7_8_b0
            · exact ok_root_8_7_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
            · exact ok_root_8_7_8_b2
            · exact ok_root_8_7_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix424)
            · exact ok_root_8_7_8_b4
            · exact ok_root_8_7_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix426)
            · exact ok_root_8_7_8_b6
            · exact ok_root_8_7_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_8_7_8_b8
            · exact ok_root_8_7_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_8_7_8_b10
            · exact ok_root_8_7_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_8_7_8_b12
            · exact ok_root_8_7_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_8_7_8_b14
            · exact ok_root_8_7_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix442)
            · exact ok_root_8_7_8_b16
            · exact ok_root_8_7_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix455)
            · exact ok_root_8_7_8_b18
            · exact ok_root_8_7_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
            · exact ok_root_8_7_8_b20
            · exact ok_root_8_7_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
            · exact ok_root_8_7_8_b22
            · exact ok_root_8_7_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
            · exact ok_root_8_7_8_b24
            · exact ok_root_8_7_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
            · exact ok_root_8_7_8_b26
            · exact ok_root_8_7_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_8_7_8_b28
            · exact ok_root_8_7_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
            · exact ok_root_8_7_8_b30
            · exact ok_root_8_7_8_b31

private theorem ok_root_8_7_9 : run_root_8_7 T5_9 suffix1003 = some suffix1211 := by decide +kernel

private theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix1211 = some suffix1211 := by decide +kernel

private theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix1211 = some suffix1211 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix415 = some suffix1211 := by
  have h12 : allH [] run_root_8_7 suffix1211 = some suffix1211 := rfl
  have h11 := prepend (f := run_root_8_7) ok_root_8_7_11 h12
  have h10 := prepend (f := run_root_8_7) ok_root_8_7_10 h11
  have h9 := prepend (f := run_root_8_7) ok_root_8_7_9 h10
  have h8 := prepend (f := run_root_8_7) ok_root_8_7_8 h9
  have h7 := prepend (f := run_root_8_7) ok_root_8_7_7 h8
  have h6 := prepend (f := run_root_8_7) ok_root_8_7_6 h7
  have h5 := prepend (f := run_root_8_7) ok_root_8_7_5 h6
  have h4 := prepend (f := run_root_8_7) ok_root_8_7_4 h5
  have h3 := prepend (f := run_root_8_7) ok_root_8_7_3 h4
  have h2 := prepend (f := run_root_8_7) ok_root_8_7_2 h3
  have h1 := prepend (f := run_root_8_7) ok_root_8_7_1 h2
  have h0 := prepend (f := run_root_8_7) ok_root_8_7_0 h1
  exact h0

private noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_8.v).add T4_8.v).add v.v) T1_4 T2_0 T3_8 T4_8 v

private theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix1211 = some suffix1211 := by decide +kernel

private theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix1211 = some suffix1211 := by decide +kernel

private theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix1211 = some suffix1211 := by decide +kernel

private theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix1211 = some suffix1211 := by decide +kernel

private theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix1211 = some suffix1211 := by decide +kernel

private theorem ok_root_8_8_5 : run_root_8_8 T5_5 suffix1211 = some suffix1211 := by decide +kernel

private theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix1211 = some suffix1211 := by decide +kernel

private theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix1211 = some suffix1211 := by decide +kernel

private theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix1211 = some suffix1333 := by decide +kernel

private theorem ok_root_8_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.l T3_8.l T4_8.l T5_9.l suffix1334 = some suffix1334 := by decide +kernel

private theorem ok_root_8_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.l T3_8.l T4_8.l T5_9.r suffix1334 = some suffix1334 := by decide +kernel

private theorem ok_root_8_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.l T3_8.l T4_8.r T5_9.l suffix1334 = some suffix1334 := by decide +kernel

private theorem ok_root_8_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.l T3_8.l T4_8.r T5_9.r suffix1334 = some suffix1334 := by decide +kernel

private theorem ok_root_8_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.l T3_8.r T4_8.l T5_9.l suffix1334 = some suffix1340 := by decide +kernel

private theorem ok_root_8_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.l T3_8.r T4_8.l T5_9.r suffix1340 = some suffix1341 := by decide +kernel

private theorem ok_root_8_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.l T3_8.r T4_8.r T5_9.l suffix1341 = some suffix1342 := by decide +kernel

private theorem ok_root_8_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.l T3_8.r T4_8.r T5_9.r suffix1342 = some suffix1342 := by decide +kernel

private theorem ok_root_8_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.r T3_8.l T4_8.l T5_9.l suffix1342 = some suffix1342 := by decide +kernel

private theorem ok_root_8_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.r T3_8.l T4_8.l T5_9.r suffix1342 = some suffix1342 := by decide +kernel

private theorem ok_root_8_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.r T3_8.l T4_8.r T5_9.l suffix1342 = some suffix1342 := by decide +kernel

private theorem ok_root_8_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.r T3_8.l T4_8.r T5_9.r suffix1342 = some suffix1342 := by decide +kernel

private theorem ok_root_8_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.r T3_8.r T4_8.l T5_9.l suffix1342 = some suffix1342 := by decide +kernel

private theorem ok_root_8_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.r T3_8.r T4_8.l T5_9.r suffix1342 = some suffix1342 := by decide +kernel

private theorem ok_root_8_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.r T3_8.r T4_8.r T5_9.l suffix1342 = some suffix1342 := by decide +kernel

private theorem ok_root_8_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.r T3_8.r T4_8.r T5_9.r suffix1342 = some suffix1342 := by decide +kernel

private theorem ok_root_8_8_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.l T3_8.l T4_8.l T5_9.l suffix1342 = some suffix1346 := by decide +kernel

private theorem ok_root_8_8_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.l T3_8.l T4_8.l T5_9.r suffix1346 = some suffix1347 := by decide +kernel

private theorem ok_root_8_8_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.l T3_8.l T4_8.r T5_9.l suffix1347 = some suffix1347 := by decide +kernel

private theorem ok_root_8_8_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.l T3_8.l T4_8.r T5_9.r suffix1347 = some suffix1347 := by decide +kernel

private theorem ok_root_8_8_9_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.l suffix1348 = some suffix1349 := by decide +kernel

private theorem ok_root_8_8_9_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.r suffix1349 = some suffix1350 := by decide +kernel

private theorem ok_root_8_8_9_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.l suffix1350 = some suffix1351 := by decide +kernel

private theorem ok_root_8_8_9_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.r suffix1351 = some suffix1352 := by decide +kernel

private theorem ok_root_8_8_9_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.l suffix1352 = some suffix1385 := by decide +kernel

private theorem ok_root_8_8_9_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.r suffix1385 = some suffix1408 := by decide +kernel

private theorem ok_root_8_8_9_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.l suffix1408 = some suffix1431 := by decide +kernel

private theorem ok_root_8_8_9_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.r suffix1431 = some suffix1451 := by decide +kernel

private theorem ok_root_8_8_9_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.l suffix1451 = some suffix1451 := by decide +kernel

private theorem ok_root_8_8_9_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.r suffix1451 = some suffix1451 := by decide +kernel

private theorem ok_root_8_8_9_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.l suffix1451 = some suffix1451 := by decide +kernel

private theorem ok_root_8_8_9_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.r suffix1451 = some suffix1451 := by decide +kernel

private theorem ok_root_8_8_9_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.l suffix1451 = some suffix1452 := by decide +kernel

private theorem ok_root_8_8_9_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.r suffix1452 = some suffix1453 := by decide +kernel

private theorem ok_root_8_8_9_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.l suffix1453 = some suffix1454 := by decide +kernel

private theorem ok_root_8_8_9_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.r suffix1454 = some suffix1455 := by decide +kernel

private theorem ok_root_8_8_9_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.l suffix1455 = some suffix1486 := by decide +kernel

private theorem ok_root_8_8_9_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.r suffix1486 = some suffix1487 := by decide +kernel

private theorem ok_root_8_8_9_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.l suffix1487 = some suffix1488 := by decide +kernel

private theorem ok_root_8_8_9_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.r suffix1488 = some suffix1489 := by decide +kernel

private theorem ok_root_8_8_9_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.l suffix1489 = some suffix1522 := by decide +kernel

private theorem ok_root_8_8_9_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.r suffix1522 = some suffix1555 := by decide +kernel

private theorem ok_root_8_8_9_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.l suffix1555 = some suffix1588 := by decide +kernel

private theorem ok_root_8_8_9_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.r suffix1588 = some suffix1621 := by decide +kernel

private theorem ok_root_8_8_9_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.l suffix1621 = some suffix1622 := by decide +kernel

private theorem ok_root_8_8_9_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.r suffix1622 = some suffix1623 := by decide +kernel

private theorem ok_root_8_8_9_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.l suffix1623 = some suffix1624 := by decide +kernel

private theorem ok_root_8_8_9_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.r suffix1624 = some suffix1625 := by decide +kernel

private theorem ok_root_8_8_9_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.l suffix1625 = some suffix1626 := by decide +kernel

private theorem ok_root_8_8_9_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.r suffix1626 = some suffix1627 := by decide +kernel

private theorem ok_root_8_8_9_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.l suffix1627 = some suffix1628 := by decide +kernel

private theorem ok_root_8_8_9_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.r suffix1628 = some suffix1629 := by decide +kernel

private theorem ok_root_8_8_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.l T3_8.r T4_8.l T5_9.l suffix1347 = some suffix1629 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_0.l T3_8.r T4_8.l T5_9.l suffix1348 = some suffix1629
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1455)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1352)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1349)
            · exact ok_root_8_8_9_b20_b0
            · exact ok_root_8_8_9_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
            · exact ok_root_8_8_9_b20_b2
            · exact ok_root_8_8_9_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1385)
            · exact ok_root_8_8_9_b20_b4
            · exact ok_root_8_8_9_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
            · exact ok_root_8_8_9_b20_b6
            · exact ok_root_8_8_9_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
            · exact ok_root_8_8_9_b20_b8
            · exact ok_root_8_8_9_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
            · exact ok_root_8_8_9_b20_b10
            · exact ok_root_8_8_9_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
            · exact ok_root_8_8_9_b20_b12
            · exact ok_root_8_8_9_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1454)
            · exact ok_root_8_8_9_b20_b14
            · exact ok_root_8_8_9_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
            · exact ok_root_8_8_9_b20_b16
            · exact ok_root_8_8_9_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
            · exact ok_root_8_8_9_b20_b18
            · exact ok_root_8_8_9_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1522)
            · exact ok_root_8_8_9_b20_b20
            · exact ok_root_8_8_9_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1588)
            · exact ok_root_8_8_9_b20_b22
            · exact ok_root_8_8_9_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
            · exact ok_root_8_8_9_b20_b24
            · exact ok_root_8_8_9_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
            · exact ok_root_8_8_9_b20_b26
            · exact ok_root_8_8_9_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
            · exact ok_root_8_8_9_b20_b28
            · exact ok_root_8_8_9_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
            · exact ok_root_8_8_9_b20_b30
            · exact ok_root_8_8_9_b20_b31

private theorem ok_root_8_8_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.l T3_8.r T4_8.l T5_9.r suffix1629 = some suffix1639 := by decide +kernel

private theorem ok_root_8_8_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.l T3_8.r T4_8.r T5_9.l suffix1639 = some suffix1648 := by decide +kernel

private theorem ok_root_8_8_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.l T3_8.r T4_8.r T5_9.r suffix1648 = some suffix1653 := by decide +kernel

private theorem ok_root_8_8_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.r T3_8.l T4_8.l T5_9.l suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_8_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.r T3_8.l T4_8.l T5_9.r suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_8_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.r T3_8.l T4_8.r T5_9.l suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_8_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.r T3_8.l T4_8.r T5_9.r suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_8_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.r T3_8.r T4_8.l T5_9.l suffix1653 = some suffix1656 := by decide +kernel

private theorem ok_root_8_8_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.r T3_8.r T4_8.l T5_9.r suffix1656 = some suffix1656 := by decide +kernel

private theorem ok_root_8_8_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.r T3_8.r T4_8.r T5_9.l suffix1656 = some suffix1656 := by decide +kernel

private theorem ok_root_8_8_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.r T3_8.r T4_8.r T5_9.r suffix1656 = some suffix1656 := by decide +kernel

private theorem ok_root_8_8_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_8.v).add T4_8.v).add T5_9.v) T1_4 T2_0 T3_8 T4_8 T5_9 suffix1333 = some suffix1656 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_0 T3_8 T4_8 T5_9 suffix1334 = some suffix1656
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
            · exact ok_root_8_8_9_b0
            · exact ok_root_8_8_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
            · exact ok_root_8_8_9_b2
            · exact ok_root_8_8_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1340)
            · exact ok_root_8_8_9_b4
            · exact ok_root_8_8_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_8_8_9_b6
            · exact ok_root_8_8_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_8_8_9_b8
            · exact ok_root_8_8_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_8_8_9_b10
            · exact ok_root_8_8_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_8_8_9_b12
            · exact ok_root_8_8_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_8_8_9_b14
            · exact ok_root_8_8_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1346)
            · exact ok_root_8_8_9_b16
            · exact ok_root_8_8_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
            · exact ok_root_8_8_9_b18
            · exact ok_root_8_8_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1629)
            · exact ok_root_8_8_9_b20
            · exact ok_root_8_8_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1648)
            · exact ok_root_8_8_9_b22
            · exact ok_root_8_8_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
            · exact ok_root_8_8_9_b24
            · exact ok_root_8_8_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
            · exact ok_root_8_8_9_b26
            · exact ok_root_8_8_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
            · exact ok_root_8_8_9_b28
            · exact ok_root_8_8_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
            · exact ok_root_8_8_9_b30
            · exact ok_root_8_8_9_b31

private theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix1656 = some suffix1657 := by decide +kernel

private theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix1657 = some suffix1657 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix1211 = some suffix1657 := by
  have h12 : allH [] run_root_8_8 suffix1657 = some suffix1657 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

private theorem ok_root_8_9 : run_root_8 T4_9 suffix1657 = some suffix1659 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix1659 = some suffix1659 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix1659 = some suffix1659 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix407 = some suffix1659 := by
  have h12 : allH [] run_root_8 suffix1659 = some suffix1659 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_0.v).add T3_9.v).add v.v) T1_4 T2_0 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix1659 = some suffix1661 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix1661 = some suffix1662 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix1662 = some suffix1663 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix1663 = some suffix1663 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix1663 = some suffix1663 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix1663 = some suffix1663 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix1663 = some suffix1666 := by decide +kernel

private noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_9.v).add T4_7.v).add v.v) T1_4 T2_0 T3_9 T4_7 v

private theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix1666 = some suffix1666 := by decide +kernel

private theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix1666 = some suffix1666 := by decide +kernel

private theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix1666 = some suffix1666 := by decide +kernel

private theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix1666 = some suffix1666 := by decide +kernel

private theorem ok_root_9_7_4 : run_root_9_7 T5_4 suffix1666 = some suffix1666 := by decide +kernel

private theorem ok_root_9_7_5 : run_root_9_7 T5_5 suffix1666 = some suffix1666 := by decide +kernel

private theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix1666 = some suffix1666 := by decide +kernel

private theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix1666 = some suffix1668 := by decide +kernel

private theorem ok_root_9_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.l T4_7.l T5_8.l suffix1669 = some suffix1670 := by decide +kernel

private theorem ok_root_9_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.l T4_7.l T5_8.r suffix1670 = some suffix1671 := by decide +kernel

private theorem ok_root_9_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.l T4_7.r T5_8.l suffix1671 = some suffix1672 := by decide +kernel

private theorem ok_root_9_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.l T4_7.r T5_8.r suffix1672 = some suffix1680 := by decide +kernel

private theorem ok_root_9_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.r T4_7.l T5_8.l suffix1680 = some suffix1680 := by decide +kernel

private theorem ok_root_9_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.r T4_7.l T5_8.r suffix1680 = some suffix1680 := by decide +kernel

private theorem ok_root_9_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.r T4_7.r T5_8.l suffix1680 = some suffix1680 := by decide +kernel

private theorem ok_root_9_7_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.r T4_7.r T5_8.r suffix1680 = some suffix1681 := by decide +kernel

private theorem ok_root_9_7_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.l T4_7.l T5_8.l suffix1681 = some suffix1681 := by decide +kernel

private theorem ok_root_9_7_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.l T4_7.l T5_8.r suffix1681 = some suffix1681 := by decide +kernel

private theorem ok_root_9_7_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.l T4_7.r T5_8.l suffix1681 = some suffix1681 := by decide +kernel

private theorem ok_root_9_7_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.l T4_7.r T5_8.r suffix1681 = some suffix1682 := by decide +kernel

private theorem ok_root_9_7_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.r T4_7.l T5_8.l suffix1682 = some suffix1682 := by decide +kernel

private theorem ok_root_9_7_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.r T4_7.l T5_8.r suffix1682 = some suffix1682 := by decide +kernel

private theorem ok_root_9_7_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.r T4_7.r T5_8.l suffix1682 = some suffix1682 := by decide +kernel

private theorem ok_root_9_7_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.r T4_7.r T5_8.r suffix1682 = some suffix1682 := by decide +kernel

private theorem ok_root_9_7_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.l T4_7.l T5_8.l suffix1682 = some suffix1686 := by decide +kernel

private theorem ok_root_9_7_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.l T4_7.l T5_8.r suffix1686 = some suffix1700 := by decide +kernel

private theorem ok_root_9_7_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.l T4_7.r T5_8.l suffix1700 = some suffix1716 := by decide +kernel

private theorem ok_root_9_7_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.l suffix1717 = some suffix1718 := by decide +kernel

private theorem ok_root_9_7_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.r suffix1718 = some suffix1719 := by decide +kernel

private theorem ok_root_9_7_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.l suffix1719 = some suffix1720 := by decide +kernel

private theorem ok_root_9_7_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.r suffix1720 = some suffix1753 := by decide +kernel

private theorem ok_root_9_7_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.l suffix1753 = some suffix1754 := by decide +kernel

private theorem ok_root_9_7_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.r suffix1754 = some suffix1755 := by decide +kernel

private theorem ok_root_9_7_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.l suffix1755 = some suffix1756 := by decide +kernel

private theorem ok_root_9_7_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.r suffix1756 = some suffix1757 := by decide +kernel

private theorem ok_root_9_7_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.l suffix1757 = some suffix1758 := by decide +kernel

private theorem ok_root_9_7_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.r suffix1758 = some suffix1759 := by decide +kernel

private theorem ok_root_9_7_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.l suffix1759 = some suffix1760 := by decide +kernel

private theorem ok_root_9_7_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.r suffix1760 = some suffix1761 := by decide +kernel

private theorem ok_root_9_7_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.l suffix1761 = some suffix1762 := by decide +kernel

private theorem ok_root_9_7_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.r suffix1762 = some suffix1763 := by decide +kernel

private theorem ok_root_9_7_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.l suffix1763 = some suffix1764 := by decide +kernel

private theorem ok_root_9_7_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.r suffix1764 = some suffix1765 := by decide +kernel

private theorem ok_root_9_7_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.l suffix1765 = some suffix1798 := by decide +kernel

private theorem ok_root_9_7_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.r suffix1798 = some suffix1831 := by decide +kernel

private theorem ok_root_9_7_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.l suffix1831 = some suffix1864 := by decide +kernel

private theorem ok_root_9_7_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.r suffix1864 = some suffix1897 := by decide +kernel

private theorem ok_root_9_7_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.l suffix1897 = some suffix1898 := by decide +kernel

private theorem ok_root_9_7_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.r suffix1898 = some suffix1899 := by decide +kernel

private theorem ok_root_9_7_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.l suffix1899 = some suffix1930 := by decide +kernel

private theorem ok_root_9_7_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.r suffix1930 = some suffix1963 := by decide +kernel

private theorem ok_root_9_7_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.l suffix1963 = some suffix1988 := by decide +kernel

private theorem ok_root_9_7_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.r suffix1988 = some suffix1989 := by decide +kernel

private theorem ok_root_9_7_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.l suffix1989 = some suffix2021 := by decide +kernel

private theorem ok_root_9_7_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.r suffix2021 = some suffix2054 := by decide +kernel

private theorem ok_root_9_7_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.l suffix2054 = some suffix2055 := by decide +kernel

private theorem ok_root_9_7_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.r suffix2055 = some suffix2056 := by decide +kernel

private theorem ok_root_9_7_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.l suffix2056 = some suffix2057 := by decide +kernel

private theorem ok_root_9_7_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.r suffix2057 = some suffix2090 := by decide +kernel

private theorem ok_root_9_7_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.l T4_7.r T5_8.r suffix1716 = some suffix2090 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_0.l T3_9.l T4_7.r T5_8.r suffix1717 = some suffix2090
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1718)
            · exact ok_root_9_7_8_b19_b0
            · exact ok_root_9_7_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_9_7_8_b19_b2
            · exact ok_root_9_7_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
            · exact ok_root_9_7_8_b19_b4
            · exact ok_root_9_7_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
            · exact ok_root_9_7_8_b19_b6
            · exact ok_root_9_7_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
            · exact ok_root_9_7_8_b19_b8
            · exact ok_root_9_7_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1760)
            · exact ok_root_9_7_8_b19_b10
            · exact ok_root_9_7_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
            · exact ok_root_9_7_8_b19_b12
            · exact ok_root_9_7_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
            · exact ok_root_9_7_8_b19_b14
            · exact ok_root_9_7_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
            · exact ok_root_9_7_8_b19_b16
            · exact ok_root_9_7_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
            · exact ok_root_9_7_8_b19_b18
            · exact ok_root_9_7_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
            · exact ok_root_9_7_8_b19_b20
            · exact ok_root_9_7_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1930)
            · exact ok_root_9_7_8_b19_b22
            · exact ok_root_9_7_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2054)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1988)
            · exact ok_root_9_7_8_b19_b24
            · exact ok_root_9_7_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2021)
            · exact ok_root_9_7_8_b19_b26
            · exact ok_root_9_7_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
            · exact ok_root_9_7_8_b19_b28
            · exact ok_root_9_7_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2057)
            · exact ok_root_9_7_8_b19_b30
            · exact ok_root_9_7_8_b19_b31

private theorem ok_root_9_7_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.r T4_7.l T5_8.l suffix2090 = some suffix2090 := by decide +kernel

private theorem ok_root_9_7_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.r T4_7.l T5_8.r suffix2090 = some suffix2091 := by decide +kernel

private theorem ok_root_9_7_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.r T4_7.r T5_8.l suffix2091 = some suffix2092 := by decide +kernel

private theorem ok_root_9_7_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.r T4_7.r T5_8.r suffix2092 = some suffix2104 := by decide +kernel

private theorem ok_root_9_7_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.l T4_7.l T5_8.l suffix2104 = some suffix2105 := by decide +kernel

private theorem ok_root_9_7_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.l T4_7.l T5_8.r suffix2105 = some suffix2106 := by decide +kernel

private theorem ok_root_9_7_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.l T4_7.r T5_8.l suffix2106 = some suffix2107 := by decide +kernel

private theorem ok_root_9_7_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.l T4_7.r T5_8.r suffix2107 = some suffix2119 := by decide +kernel

private theorem ok_root_9_7_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.r T4_7.l T5_8.l suffix2119 = some suffix2119 := by decide +kernel

private theorem ok_root_9_7_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.r T4_7.l T5_8.r suffix2119 = some suffix2119 := by decide +kernel

private theorem ok_root_9_7_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.r T4_7.r T5_8.l suffix2119 = some suffix2120 := by decide +kernel

private theorem ok_root_9_7_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.r T4_7.r T5_8.r suffix2120 = some suffix2123 := by decide +kernel

private theorem ok_root_9_7_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_9.v).add T4_7.v).add T5_8.v) T1_4 T2_0 T3_9 T4_7 T5_8 suffix1668 = some suffix2123 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_0 T3_9 T4_7 T5_8 suffix1669 = some suffix2123
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
            · exact ok_root_9_7_8_b0
            · exact ok_root_9_7_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
            · exact ok_root_9_7_8_b2
            · exact ok_root_9_7_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
            · exact ok_root_9_7_8_b4
            · exact ok_root_9_7_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
            · exact ok_root_9_7_8_b6
            · exact ok_root_9_7_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
            · exact ok_root_9_7_8_b8
            · exact ok_root_9_7_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
            · exact ok_root_9_7_8_b10
            · exact ok_root_9_7_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
            · exact ok_root_9_7_8_b12
            · exact ok_root_9_7_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
            · exact ok_root_9_7_8_b14
            · exact ok_root_9_7_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
            · exact ok_root_9_7_8_b16
            · exact ok_root_9_7_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
            · exact ok_root_9_7_8_b18
            · exact ok_root_9_7_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
            · exact ok_root_9_7_8_b20
            · exact ok_root_9_7_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2092)
            · exact ok_root_9_7_8_b22
            · exact ok_root_9_7_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2105)
            · exact ok_root_9_7_8_b24
            · exact ok_root_9_7_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2107)
            · exact ok_root_9_7_8_b26
            · exact ok_root_9_7_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
            · exact ok_root_9_7_8_b28
            · exact ok_root_9_7_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_9_7_8_b30
            · exact ok_root_9_7_8_b31

private theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix2123 = some suffix2274 := by decide +kernel

private theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix2274 = some suffix2275 := by decide +kernel

private theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix2275 = some suffix2275 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix1666 = some suffix2275 := by
  have h12 : allH [] run_root_9_7 suffix2275 = some suffix2275 := rfl
  have h11 := prepend (f := run_root_9_7) ok_root_9_7_11 h12
  have h10 := prepend (f := run_root_9_7) ok_root_9_7_10 h11
  have h9 := prepend (f := run_root_9_7) ok_root_9_7_9 h10
  have h8 := prepend (f := run_root_9_7) ok_root_9_7_8 h9
  have h7 := prepend (f := run_root_9_7) ok_root_9_7_7 h8
  have h6 := prepend (f := run_root_9_7) ok_root_9_7_6 h7
  have h5 := prepend (f := run_root_9_7) ok_root_9_7_5 h6
  have h4 := prepend (f := run_root_9_7) ok_root_9_7_4 h5
  have h3 := prepend (f := run_root_9_7) ok_root_9_7_3 h4
  have h2 := prepend (f := run_root_9_7) ok_root_9_7_2 h3
  have h1 := prepend (f := run_root_9_7) ok_root_9_7_1 h2
  have h0 := prepend (f := run_root_9_7) ok_root_9_7_0 h1
  exact h0

private noncomputable def run_root_9_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_9.v).add T4_8.v).add v.v) T1_4 T2_0 T3_9 T4_8 v

private theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix2275 = some suffix2275 := by decide +kernel

private theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix2275 = some suffix2275 := by decide +kernel

private theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix2275 = some suffix2275 := by decide +kernel

private theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix2275 = some suffix2275 := by decide +kernel

private theorem ok_root_9_8_4 : run_root_9_8 T5_4 suffix2275 = some suffix2275 := by decide +kernel

private theorem ok_root_9_8_5 : run_root_9_8 T5_5 suffix2275 = some suffix2275 := by decide +kernel

private theorem ok_root_9_8_6 : run_root_9_8 T5_6 suffix2275 = some suffix2275 := by decide +kernel

private theorem ok_root_9_8_7 : run_root_9_8 T5_7 suffix2275 = some suffix2276 := by decide +kernel

private theorem ok_root_9_8_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.l T4_8.l T5_8.l suffix2277 = some suffix2278 := by decide +kernel

private theorem ok_root_9_8_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.l T4_8.l T5_8.r suffix2278 = some suffix2287 := by decide +kernel

private theorem ok_root_9_8_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.l T4_8.r T5_8.l suffix2287 = some suffix2287 := by decide +kernel

private theorem ok_root_9_8_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.l T4_8.r T5_8.r suffix2287 = some suffix2288 := by decide +kernel

private theorem ok_root_9_8_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.r T4_8.l T5_8.l suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_9_8_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.r T4_8.l T5_8.r suffix2288 = some suffix2289 := by decide +kernel

private theorem ok_root_9_8_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.r T4_8.r T5_8.l suffix2289 = some suffix2289 := by decide +kernel

private theorem ok_root_9_8_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.r T4_8.r T5_8.r suffix2289 = some suffix2290 := by decide +kernel

private theorem ok_root_9_8_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.l T4_8.l T5_8.l suffix2290 = some suffix2290 := by decide +kernel

private theorem ok_root_9_8_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.l T4_8.l T5_8.r suffix2290 = some suffix2291 := by decide +kernel

private theorem ok_root_9_8_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.l T4_8.r T5_8.l suffix2291 = some suffix2291 := by decide +kernel

private theorem ok_root_9_8_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.l T4_8.r T5_8.r suffix2291 = some suffix2291 := by decide +kernel

private theorem ok_root_9_8_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.r T4_8.l T5_8.l suffix2291 = some suffix2291 := by decide +kernel

private theorem ok_root_9_8_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.r T4_8.l T5_8.r suffix2291 = some suffix2292 := by decide +kernel

private theorem ok_root_9_8_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.r T4_8.r T5_8.l suffix2292 = some suffix2292 := by decide +kernel

private theorem ok_root_9_8_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.r T4_8.r T5_8.r suffix2292 = some suffix2292 := by decide +kernel

private theorem ok_root_9_8_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.l T4_8.l T5_8.l suffix2292 = some suffix2301 := by decide +kernel

private theorem ok_root_9_8_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.l suffix2302 = some suffix2303 := by decide +kernel

private theorem ok_root_9_8_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.r suffix2303 = some suffix2336 := by decide +kernel

private theorem ok_root_9_8_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.l suffix2336 = some suffix2337 := by decide +kernel

private theorem ok_root_9_8_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.r suffix2337 = some suffix2338 := by decide +kernel

private theorem ok_root_9_8_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.l suffix2338 = some suffix2339 := by decide +kernel

private theorem ok_root_9_8_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.r suffix2339 = some suffix2369 := by decide +kernel

private theorem ok_root_9_8_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.l suffix2369 = some suffix2370 := by decide +kernel

private theorem ok_root_9_8_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.r suffix2370 = some suffix2371 := by decide +kernel

private theorem ok_root_9_8_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.l suffix2371 = some suffix2372 := by decide +kernel

private theorem ok_root_9_8_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.r suffix2372 = some suffix2373 := by decide +kernel

private theorem ok_root_9_8_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.l suffix2373 = some suffix2374 := by decide +kernel

private theorem ok_root_9_8_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.r suffix2374 = some suffix2375 := by decide +kernel

private theorem ok_root_9_8_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.l suffix2375 = some suffix2376 := by decide +kernel

private theorem ok_root_9_8_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.r suffix2376 = some suffix2377 := by decide +kernel

private theorem ok_root_9_8_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.l suffix2377 = some suffix2378 := by decide +kernel

private theorem ok_root_9_8_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.r suffix2378 = some suffix2379 := by decide +kernel

private theorem ok_root_9_8_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.l suffix2379 = some suffix2412 := by decide +kernel

private theorem ok_root_9_8_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.r suffix2412 = some suffix2445 := by decide +kernel

private theorem ok_root_9_8_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.l suffix2445 = some suffix2446 := by decide +kernel

private theorem ok_root_9_8_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.r suffix2446 = some suffix2479 := by decide +kernel

private theorem ok_root_9_8_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.l suffix2479 = some suffix2509 := by decide +kernel

private theorem ok_root_9_8_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.r suffix2509 = some suffix2542 := by decide +kernel

private theorem ok_root_9_8_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.l suffix2542 = some suffix2543 := by decide +kernel

private theorem ok_root_9_8_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.r suffix2543 = some suffix2576 := by decide +kernel

private theorem ok_root_9_8_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.l suffix2576 = some suffix2577 := by decide +kernel

private theorem ok_root_9_8_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.r suffix2577 = some suffix2610 := by decide +kernel

private theorem ok_root_9_8_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.l suffix2610 = some suffix2611 := by decide +kernel

private theorem ok_root_9_8_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.r suffix2611 = some suffix2638 := by decide +kernel

private theorem ok_root_9_8_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.l suffix2638 = some suffix2639 := by decide +kernel

private theorem ok_root_9_8_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.r suffix2639 = some suffix2672 := by decide +kernel

private theorem ok_root_9_8_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.l suffix2672 = some suffix2673 := by decide +kernel

private theorem ok_root_9_8_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.r suffix2673 = some suffix2706 := by decide +kernel

private theorem ok_root_9_8_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.l T4_8.l T5_8.r suffix2301 = some suffix2706 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_0.l T3_9.l T4_8.l T5_8.r suffix2302 = some suffix2706
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2379)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2371)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2338)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2303)
            · exact ok_root_9_8_8_b17_b0
            · exact ok_root_9_8_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
            · exact ok_root_9_8_8_b17_b2
            · exact ok_root_9_8_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
            · exact ok_root_9_8_8_b17_b4
            · exact ok_root_9_8_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2370)
            · exact ok_root_9_8_8_b17_b6
            · exact ok_root_9_8_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2372)
            · exact ok_root_9_8_8_b17_b8
            · exact ok_root_9_8_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2374)
            · exact ok_root_9_8_8_b17_b10
            · exact ok_root_9_8_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2376)
            · exact ok_root_9_8_8_b17_b12
            · exact ok_root_9_8_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2378)
            · exact ok_root_9_8_8_b17_b14
            · exact ok_root_9_8_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2412)
            · exact ok_root_9_8_8_b17_b16
            · exact ok_root_9_8_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2446)
            · exact ok_root_9_8_8_b17_b18
            · exact ok_root_9_8_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
            · exact ok_root_9_8_8_b17_b20
            · exact ok_root_9_8_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2543)
            · exact ok_root_9_8_8_b17_b22
            · exact ok_root_9_8_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_9_8_8_b17_b24
            · exact ok_root_9_8_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
            · exact ok_root_9_8_8_b17_b26
            · exact ok_root_9_8_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2639)
            · exact ok_root_9_8_8_b17_b28
            · exact ok_root_9_8_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_9_8_8_b17_b30
            · exact ok_root_9_8_8_b17_b31

private theorem ok_root_9_8_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.l T4_8.r T5_8.l suffix2706 = some suffix2707 := by decide +kernel

private theorem ok_root_9_8_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.l T4_8.r T5_8.r suffix2707 = some suffix2720 := by decide +kernel

private theorem ok_root_9_8_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.r T4_8.l T5_8.l suffix2720 = some suffix2723 := by decide +kernel

private theorem ok_root_9_8_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.r T4_8.l T5_8.r suffix2723 = some suffix2826 := by decide +kernel

private theorem ok_root_9_8_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.r T4_8.r T5_8.l suffix2826 = some suffix2827 := by decide +kernel

private theorem ok_root_9_8_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.r T4_8.r T5_8.r suffix2827 = some suffix2839 := by decide +kernel

private theorem ok_root_9_8_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.l T4_8.l T5_8.l suffix2839 = some suffix2840 := by decide +kernel

private theorem ok_root_9_8_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.l T4_8.l T5_8.r suffix2840 = some suffix2853 := by decide +kernel

private theorem ok_root_9_8_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.l T4_8.r T5_8.l suffix2853 = some suffix2853 := by decide +kernel

private theorem ok_root_9_8_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.l T4_8.r T5_8.r suffix2853 = some suffix2854 := by decide +kernel

private theorem ok_root_9_8_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.r T4_8.l T5_8.l suffix2854 = some suffix2855 := by decide +kernel

private theorem ok_root_9_8_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.r T4_8.l T5_8.r suffix2855 = some suffix2867 := by decide +kernel

private theorem ok_root_9_8_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.r T4_8.r T5_8.l suffix2867 = some suffix2867 := by decide +kernel

private theorem ok_root_9_8_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.r T4_8.r T5_8.r suffix2867 = some suffix2870 := by decide +kernel

private theorem ok_root_9_8_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_9.v).add T4_8.v).add T5_8.v) T1_4 T2_0 T3_9 T4_8 T5_8 suffix2276 = some suffix2870 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_0 T3_9 T4_8 T5_8 suffix2277 = some suffix2870
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2278)
            · exact ok_root_9_8_8_b0
            · exact ok_root_9_8_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2287)
            · exact ok_root_9_8_8_b2
            · exact ok_root_9_8_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_9_8_8_b4
            · exact ok_root_9_8_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
            · exact ok_root_9_8_8_b6
            · exact ok_root_9_8_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_9_8_8_b8
            · exact ok_root_9_8_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
            · exact ok_root_9_8_8_b10
            · exact ok_root_9_8_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
            · exact ok_root_9_8_8_b12
            · exact ok_root_9_8_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
            · exact ok_root_9_8_8_b14
            · exact ok_root_9_8_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2720)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2301)
            · exact ok_root_9_8_8_b16
            · exact ok_root_9_8_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
            · exact ok_root_9_8_8_b18
            · exact ok_root_9_8_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2723)
            · exact ok_root_9_8_8_b20
            · exact ok_root_9_8_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
            · exact ok_root_9_8_8_b22
            · exact ok_root_9_8_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
            · exact ok_root_9_8_8_b24
            · exact ok_root_9_8_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
            · exact ok_root_9_8_8_b26
            · exact ok_root_9_8_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2855)
            · exact ok_root_9_8_8_b28
            · exact ok_root_9_8_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
            · exact ok_root_9_8_8_b30
            · exact ok_root_9_8_8_b31

private theorem ok_root_9_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.l T3_9.l T4_8.l T5_9.l suffix2871 = some suffix2884 := by decide +kernel

private theorem ok_root_9_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.l T3_9.l T4_8.l T5_9.r suffix2884 = some suffix2887 := by decide +kernel

private theorem ok_root_9_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.l T3_9.l T4_8.r T5_9.l suffix2887 = some suffix2892 := by decide +kernel

private theorem ok_root_9_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.l T3_9.l T4_8.r T5_9.r suffix2892 = some suffix2894 := by decide +kernel

private theorem ok_root_9_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.l T3_9.r T4_8.l T5_9.l suffix2894 = some suffix2895 := by decide +kernel

private theorem ok_root_9_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.l T3_9.r T4_8.l T5_9.r suffix2895 = some suffix2895 := by decide +kernel

private theorem ok_root_9_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.l T3_9.r T4_8.r T5_9.l suffix2895 = some suffix2898 := by decide +kernel

private theorem ok_root_9_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.l T3_9.r T4_8.r T5_9.r suffix2898 = some suffix2899 := by decide +kernel

private theorem ok_root_9_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.r T3_9.l T4_8.l T5_9.l suffix2899 = some suffix2900 := by decide +kernel

private theorem ok_root_9_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.r T3_9.l T4_8.l T5_9.r suffix2900 = some suffix2900 := by decide +kernel

private theorem ok_root_9_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.r T3_9.l T4_8.r T5_9.l suffix2900 = some suffix2900 := by decide +kernel

private theorem ok_root_9_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.r T3_9.l T4_8.r T5_9.r suffix2900 = some suffix2900 := by decide +kernel

private theorem ok_root_9_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.r T3_9.r T4_8.l T5_9.l suffix2900 = some suffix2901 := by decide +kernel

private theorem ok_root_9_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.r T3_9.r T4_8.l T5_9.r suffix2901 = some suffix2901 := by decide +kernel

private theorem ok_root_9_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.r T3_9.r T4_8.r T5_9.l suffix2901 = some suffix2902 := by decide +kernel

private theorem ok_root_9_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.r T3_9.r T4_8.r T5_9.r suffix2902 = some suffix2902 := by decide +kernel

private theorem ok_root_9_8_9_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.l suffix2903 = some suffix2936 := by decide +kernel

private theorem ok_root_9_8_9_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.r suffix2936 = some suffix2967 := by decide +kernel

private theorem ok_root_9_8_9_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.l suffix2967 = some suffix3000 := by decide +kernel

private theorem ok_root_9_8_9_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.r suffix3000 = some suffix3032 := by decide +kernel

private theorem ok_root_9_8_9_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.l suffix3032 = some suffix3065 := by decide +kernel

private theorem ok_root_9_8_9_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.r suffix3065 = some suffix3082 := by decide +kernel

private theorem ok_root_9_8_9_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.l suffix3082 = some suffix3115 := by decide +kernel

private theorem ok_root_9_8_9_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.r suffix3115 = some suffix3146 := by decide +kernel

private theorem ok_root_9_8_9_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.l suffix3146 = some suffix3147 := by decide +kernel

private theorem ok_root_9_8_9_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.r suffix3147 = some suffix3148 := by decide +kernel

private theorem ok_root_9_8_9_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.l suffix3148 = some suffix3149 := by decide +kernel

private theorem ok_root_9_8_9_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.r suffix3149 = some suffix3150 := by decide +kernel

private theorem ok_root_9_8_9_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.l suffix3150 = some suffix3151 := by decide +kernel

private theorem ok_root_9_8_9_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.r suffix3151 = some suffix3152 := by decide +kernel

private theorem ok_root_9_8_9_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.l suffix3152 = some suffix3177 := by decide +kernel

private theorem ok_root_9_8_9_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.r suffix3177 = some suffix3178 := by decide +kernel

private theorem ok_root_9_8_9_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.l suffix3178 = some suffix3211 := by decide +kernel

private theorem ok_root_9_8_9_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.r suffix3211 = some suffix3244 := by decide +kernel

private theorem ok_root_9_8_9_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.l suffix3244 = some suffix3277 := by decide +kernel

private theorem ok_root_9_8_9_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.r suffix3277 = some suffix3310 := by decide +kernel

private theorem ok_root_9_8_9_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.l suffix3310 = some suffix3343 := by decide +kernel

private theorem ok_root_9_8_9_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.r suffix3343 = some suffix3374 := by decide +kernel

private theorem ok_root_9_8_9_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.l suffix3374 = some suffix3407 := by decide +kernel

private theorem ok_root_9_8_9_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.r suffix3407 = some suffix3440 := by decide +kernel

private theorem ok_root_9_8_9_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.l suffix3440 = some suffix3473 := by decide +kernel

private theorem ok_root_9_8_9_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.r suffix3473 = some suffix3505 := by decide +kernel

private theorem ok_root_9_8_9_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.l suffix3505 = some suffix3538 := by decide +kernel

private theorem ok_root_9_8_9_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.r suffix3538 = some suffix3570 := by decide +kernel

private theorem ok_root_9_8_9_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.l suffix3570 = some suffix3603 := by decide +kernel

private theorem ok_root_9_8_9_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.r suffix3603 = some suffix3635 := by decide +kernel

private theorem ok_root_9_8_9_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.l suffix3635 = some suffix3668 := by decide +kernel

private theorem ok_root_9_8_9_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.r suffix3668 = some suffix3701 := by decide +kernel

private theorem ok_root_9_8_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.l T3_9.l T4_8.l T5_9.l suffix2902 = some suffix3701 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_0.l T3_9.l T4_8.l T5_9.l suffix2903 = some suffix3701
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3178)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3146)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
            · exact ok_root_9_8_9_b16_b0
            · exact ok_root_9_8_9_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3000)
            · exact ok_root_9_8_9_b16_b2
            · exact ok_root_9_8_9_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
            · exact ok_root_9_8_9_b16_b4
            · exact ok_root_9_8_9_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
            · exact ok_root_9_8_9_b16_b6
            · exact ok_root_9_8_9_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
            · exact ok_root_9_8_9_b16_b8
            · exact ok_root_9_8_9_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
            · exact ok_root_9_8_9_b16_b10
            · exact ok_root_9_8_9_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
            · exact ok_root_9_8_9_b16_b12
            · exact ok_root_9_8_9_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3177)
            · exact ok_root_9_8_9_b16_b14
            · exact ok_root_9_8_9_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3440)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3211)
            · exact ok_root_9_8_9_b16_b16
            · exact ok_root_9_8_9_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
            · exact ok_root_9_8_9_b16_b18
            · exact ok_root_9_8_9_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3343)
            · exact ok_root_9_8_9_b16_b20
            · exact ok_root_9_8_9_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
            · exact ok_root_9_8_9_b16_b22
            · exact ok_root_9_8_9_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
            · exact ok_root_9_8_9_b16_b24
            · exact ok_root_9_8_9_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3538)
            · exact ok_root_9_8_9_b16_b26
            · exact ok_root_9_8_9_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
            · exact ok_root_9_8_9_b16_b28
            · exact ok_root_9_8_9_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
            · exact ok_root_9_8_9_b16_b30
            · exact ok_root_9_8_9_b16_b31

private theorem ok_root_9_8_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.l T3_9.l T4_8.l T5_9.r suffix3701 = some suffix3776 := by decide +kernel

private theorem ok_root_9_8_9_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.r.l T5_9.l.l suffix3777 = some suffix3778 := by decide +kernel

private theorem ok_root_9_8_9_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.r.l T5_9.l.r suffix3778 = some suffix3798 := by decide +kernel

private theorem ok_root_9_8_9_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.r.r T5_9.l.l suffix3798 = some suffix3798 := by decide +kernel

private theorem ok_root_9_8_9_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.r.r T5_9.l.r suffix3798 = some suffix3799 := by decide +kernel

private theorem ok_root_9_8_9_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.r.l T5_9.l.l suffix3799 = some suffix3824 := by decide +kernel

private theorem ok_root_9_8_9_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.r.l T5_9.l.r suffix3824 = some suffix3851 := by decide +kernel

private theorem ok_root_9_8_9_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.r.r T5_9.l.l suffix3851 = some suffix3852 := by decide +kernel

private theorem ok_root_9_8_9_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.r.r T5_9.l.r suffix3852 = some suffix3853 := by decide +kernel

private theorem ok_root_9_8_9_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.r.l T5_9.l.l suffix3853 = some suffix3854 := by decide +kernel

private theorem ok_root_9_8_9_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.r.l T5_9.l.r suffix3854 = some suffix3855 := by decide +kernel

private theorem ok_root_9_8_9_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.r.r T5_9.l.l suffix3855 = some suffix3855 := by decide +kernel

private theorem ok_root_9_8_9_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.r.r T5_9.l.r suffix3855 = some suffix3855 := by decide +kernel

private theorem ok_root_9_8_9_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.r.l T5_9.l.l suffix3855 = some suffix3856 := by decide +kernel

private theorem ok_root_9_8_9_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.r.l T5_9.l.r suffix3856 = some suffix3857 := by decide +kernel

private theorem ok_root_9_8_9_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.r.r T5_9.l.l suffix3857 = some suffix3858 := by decide +kernel

private theorem ok_root_9_8_9_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.r.r T5_9.l.r suffix3858 = some suffix3859 := by decide +kernel

private theorem ok_root_9_8_9_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.r.l T5_9.l.l suffix3859 = some suffix3891 := by decide +kernel

private theorem ok_root_9_8_9_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.r.l T5_9.l.r suffix3891 = some suffix3924 := by decide +kernel

private theorem ok_root_9_8_9_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.r.r T5_9.l.l suffix3924 = some suffix3925 := by decide +kernel

private theorem ok_root_9_8_9_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.r.r T5_9.l.r suffix3925 = some suffix3926 := by decide +kernel

private theorem ok_root_9_8_9_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.r.l T5_9.l.l suffix3926 = some suffix3959 := by decide +kernel

private theorem ok_root_9_8_9_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.r.l T5_9.l.r suffix3959 = some suffix3992 := by decide +kernel

private theorem ok_root_9_8_9_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.r.r T5_9.l.l suffix3992 = some suffix3993 := by decide +kernel

private theorem ok_root_9_8_9_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.r.r T5_9.l.r suffix3993 = some suffix3994 := by decide +kernel

private theorem ok_root_9_8_9_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.r.l T5_9.l.l suffix3994 = some suffix3995 := by decide +kernel

private theorem ok_root_9_8_9_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.r.l T5_9.l.r suffix3995 = some suffix3996 := by decide +kernel

private theorem ok_root_9_8_9_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.r.r T5_9.l.l suffix3996 = some suffix3997 := by decide +kernel

private theorem ok_root_9_8_9_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.r.r T5_9.l.r suffix3997 = some suffix3998 := by decide +kernel

private theorem ok_root_9_8_9_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.r.l T5_9.l.l suffix3998 = some suffix4030 := by decide +kernel

private theorem ok_root_9_8_9_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.r.l T5_9.l.r suffix4030 = some suffix4063 := by decide +kernel

private theorem ok_root_9_8_9_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.r.r T5_9.l.l suffix4063 = some suffix4064 := by decide +kernel

private theorem ok_root_9_8_9_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.r.r T5_9.l.r suffix4064 = some suffix4065 := by decide +kernel

private theorem ok_root_9_8_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.l T3_9.l T4_8.r T5_9.l suffix3776 = some suffix4065 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_0.l T3_9.l T4_8.r T5_9.l suffix3777 = some suffix4065
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3859)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3853)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3799)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
            · exact ok_root_9_8_9_b18_b0
            · exact ok_root_9_8_9_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3798)
            · exact ok_root_9_8_9_b18_b2
            · exact ok_root_9_8_9_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3824)
            · exact ok_root_9_8_9_b18_b4
            · exact ok_root_9_8_9_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3852)
            · exact ok_root_9_8_9_b18_b6
            · exact ok_root_9_8_9_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3855)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3854)
            · exact ok_root_9_8_9_b18_b8
            · exact ok_root_9_8_9_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3855)
            · exact ok_root_9_8_9_b18_b10
            · exact ok_root_9_8_9_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
            · exact ok_root_9_8_9_b18_b12
            · exact ok_root_9_8_9_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3858)
            · exact ok_root_9_8_9_b18_b14
            · exact ok_root_9_8_9_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3994)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
            · exact ok_root_9_8_9_b18_b16
            · exact ok_root_9_8_9_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3925)
            · exact ok_root_9_8_9_b18_b18
            · exact ok_root_9_8_9_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3959)
            · exact ok_root_9_8_9_b18_b20
            · exact ok_root_9_8_9_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3993)
            · exact ok_root_9_8_9_b18_b22
            · exact ok_root_9_8_9_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3998)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3995)
            · exact ok_root_9_8_9_b18_b24
            · exact ok_root_9_8_9_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3997)
            · exact ok_root_9_8_9_b18_b26
            · exact ok_root_9_8_9_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4030)
            · exact ok_root_9_8_9_b18_b28
            · exact ok_root_9_8_9_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4064)
            · exact ok_root_9_8_9_b18_b30
            · exact ok_root_9_8_9_b18_b31

private theorem ok_root_9_8_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.l T3_9.l T4_8.r T5_9.r suffix4065 = some suffix4147 := by decide +kernel

private theorem ok_root_9_8_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.l T3_9.r T4_8.l T5_9.l suffix4147 = some suffix4401 := by decide +kernel

private theorem ok_root_9_8_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.l T3_9.r T4_8.l T5_9.r suffix4401 = some suffix4418 := by decide +kernel

private theorem ok_root_9_8_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.l T3_9.r T4_8.r T5_9.l suffix4418 = some suffix4619 := by decide +kernel

private theorem ok_root_9_8_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.l T3_9.r T4_8.r T5_9.r suffix4619 = some suffix4710 := by decide +kernel

private theorem ok_root_9_8_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.r T3_9.l T4_8.l T5_9.l suffix4710 = some suffix4727 := by decide +kernel

private theorem ok_root_9_8_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.r T3_9.l T4_8.l T5_9.r suffix4727 = some suffix4728 := by decide +kernel

private theorem ok_root_9_8_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.r T3_9.l T4_8.r T5_9.l suffix4728 = some suffix4737 := by decide +kernel

private theorem ok_root_9_8_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.r T3_9.l T4_8.r T5_9.r suffix4737 = some suffix4740 := by decide +kernel

private theorem ok_root_9_8_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.r T3_9.r T4_8.l T5_9.l suffix4740 = some suffix4804 := by decide +kernel

private theorem ok_root_9_8_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.r T3_9.r T4_8.l T5_9.r suffix4804 = some suffix4808 := by decide +kernel

private theorem ok_root_9_8_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.r T3_9.r T4_8.r T5_9.l suffix4808 = some suffix4881 := by decide +kernel

private theorem ok_root_9_8_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.r T3_9.r T4_8.r T5_9.r suffix4881 = some suffix4888 := by decide +kernel

private theorem ok_root_9_8_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_9.v).add T4_8.v).add T5_9.v) T1_4 T2_0 T3_9 T4_8 T5_9 suffix2870 = some suffix4888 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_0 T3_9 T4_8 T5_9 suffix2871 = some suffix4888
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2902)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2884)
            · exact ok_root_9_8_9_b0
            · exact ok_root_9_8_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2892)
            · exact ok_root_9_8_9_b2
            · exact ok_root_9_8_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2895)
            · exact ok_root_9_8_9_b4
            · exact ok_root_9_8_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2898)
            · exact ok_root_9_8_9_b6
            · exact ok_root_9_8_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
            · exact ok_root_9_8_9_b8
            · exact ok_root_9_8_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
            · exact ok_root_9_8_9_b10
            · exact ok_root_9_8_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
            · exact ok_root_9_8_9_b12
            · exact ok_root_9_8_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2902)
            · exact ok_root_9_8_9_b14
            · exact ok_root_9_8_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4147)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
            · exact ok_root_9_8_9_b16
            · exact ok_root_9_8_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
            · exact ok_root_9_8_9_b18
            · exact ok_root_9_8_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4401)
            · exact ok_root_9_8_9_b20
            · exact ok_root_9_8_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4619)
            · exact ok_root_9_8_9_b22
            · exact ok_root_9_8_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4727)
            · exact ok_root_9_8_9_b24
            · exact ok_root_9_8_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4737)
            · exact ok_root_9_8_9_b26
            · exact ok_root_9_8_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4804)
            · exact ok_root_9_8_9_b28
            · exact ok_root_9_8_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4881)
            · exact ok_root_9_8_9_b30
            · exact ok_root_9_8_9_b31

private theorem ok_root_9_8_10 : run_root_9_8 T5_10 suffix4888 = some suffix4893 := by decide +kernel

private theorem ok_root_9_8_11 : run_root_9_8 T5_11 suffix4893 = some suffix4893 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix2275 = some suffix4893 := by
  have h12 : allH [] run_root_9_8 suffix4893 = some suffix4893 := rfl
  have h11 := prepend (f := run_root_9_8) ok_root_9_8_11 h12
  have h10 := prepend (f := run_root_9_8) ok_root_9_8_10 h11
  have h9 := prepend (f := run_root_9_8) ok_root_9_8_9 h10
  have h8 := prepend (f := run_root_9_8) ok_root_9_8_8 h9
  have h7 := prepend (f := run_root_9_8) ok_root_9_8_7 h8
  have h6 := prepend (f := run_root_9_8) ok_root_9_8_6 h7
  have h5 := prepend (f := run_root_9_8) ok_root_9_8_5 h6
  have h4 := prepend (f := run_root_9_8) ok_root_9_8_4 h5
  have h3 := prepend (f := run_root_9_8) ok_root_9_8_3 h4
  have h2 := prepend (f := run_root_9_8) ok_root_9_8_2 h3
  have h1 := prepend (f := run_root_9_8) ok_root_9_8_1 h2
  have h0 := prepend (f := run_root_9_8) ok_root_9_8_0 h1
  exact h0

private theorem ok_root_9_9 : run_root_9 T4_9 suffix4893 = some suffix4921 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix4921 = some suffix4923 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix4923 = some suffix4926 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix1659 = some suffix4926 := by
  have h12 : allH [] run_root_9 suffix4926 = some suffix4926 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix4926 = some suffix4981 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4981 = some suffix5003 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_0.v) T1_4 T2_0 L3 L4 L5 suffix0 = some suffix5003 := by
  have h12 : allH [] run_root suffix5003 = some suffix5003 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_0 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_00

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_4_0 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_0 L3 L4 L5 hs_4_0 = true := by
  rw [Replay04_00.original]
  exact Replay04_00.checked
#print axioms sub2_4_0
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_4_0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
