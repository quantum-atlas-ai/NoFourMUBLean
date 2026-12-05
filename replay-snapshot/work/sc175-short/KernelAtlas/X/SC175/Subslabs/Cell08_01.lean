import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell08_01
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_1.v).add v.v) T1_8 T2_1 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix58 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_1.v).add T3_1.v).add v.v) T1_8 T2_1 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix58 = some suffix59 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix59 = some suffix61 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix61 = some suffix65 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix65 = some suffix319 := by decide +kernel

private noncomputable def run_root_1_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_1.v).add T4_4.v).add v.v) T1_8 T2_1 T3_1 T4_4 v

private theorem ok_root_1_4_0 : run_root_1_4 T5_0 suffix319 = some suffix325 := by decide +kernel

private theorem ok_root_1_4_1 : run_root_1_4 T5_1 suffix325 = some suffix325 := by decide +kernel

private theorem ok_root_1_4_2 : run_root_1_4 T5_2 suffix325 = some suffix325 := by decide +kernel

private theorem ok_root_1_4_3 : run_root_1_4 T5_3 suffix325 = some suffix325 := by decide +kernel

private theorem ok_root_1_4_4 : run_root_1_4 T5_4 suffix325 = some suffix325 := by decide +kernel

private theorem ok_root_1_4_5 : run_root_1_4 T5_5 suffix325 = some suffix325 := by decide +kernel

private theorem ok_root_1_4_6 : run_root_1_4 T5_6 suffix325 = some suffix325 := by decide +kernel

private theorem ok_root_1_4_7 : run_root_1_4 T5_7 suffix325 = some suffix325 := by decide +kernel

private theorem ok_root_1_4_8 : run_root_1_4 T5_8 suffix325 = some suffix325 := by decide +kernel

private theorem ok_root_1_4_9 : run_root_1_4 T5_9 suffix325 = some suffix326 := by decide +kernel

private theorem ok_root_1_4_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_1.l T3_1.l T4_4.l T5_10.l suffix327 = some suffix328 := by decide +kernel

private theorem ok_root_1_4_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_1.l T3_1.l T4_4.l T5_10.r suffix328 = some suffix331 := by decide +kernel

private theorem ok_root_1_4_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_1.l T3_1.l T4_4.r T5_10.l suffix331 = some suffix331 := by decide +kernel

private theorem ok_root_1_4_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_1.l T3_1.l T4_4.r T5_10.r suffix331 = some suffix331 := by decide +kernel

private theorem ok_root_1_4_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_1.l T3_1.r T4_4.l T5_10.l suffix331 = some suffix331 := by decide +kernel

private theorem ok_root_1_4_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_1.l T3_1.r T4_4.l T5_10.r suffix331 = some suffix332 := by decide +kernel

private theorem ok_root_1_4_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_1.l T3_1.r T4_4.r T5_10.l suffix332 = some suffix332 := by decide +kernel

private theorem ok_root_1_4_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_1.l T3_1.r T4_4.r T5_10.r suffix332 = some suffix332 := by decide +kernel

private theorem ok_root_1_4_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_1.r T3_1.l T4_4.l T5_10.l suffix332 = some suffix340 := by decide +kernel

private theorem ok_root_1_4_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_1.r T3_1.l T4_4.l T5_10.r suffix340 = some suffix465 := by decide +kernel

private theorem ok_root_1_4_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_1.r T3_1.l T4_4.r T5_10.l suffix465 = some suffix465 := by decide +kernel

private theorem ok_root_1_4_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_1.r T3_1.l T4_4.r T5_10.r suffix465 = some suffix468 := by decide +kernel

private theorem ok_root_1_4_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_1.r T3_1.r T4_4.l T5_10.l suffix468 = some suffix469 := by decide +kernel

private theorem ok_root_1_4_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_1.r T3_1.r T4_4.l T5_10.r suffix469 = some suffix522 := by decide +kernel

private theorem ok_root_1_4_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_1.r T3_1.r T4_4.r T5_10.l suffix522 = some suffix522 := by decide +kernel

private theorem ok_root_1_4_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_1.r T3_1.r T4_4.r T5_10.r suffix522 = some suffix524 := by decide +kernel

private theorem ok_root_1_4_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_1.l T3_1.l T4_4.l T5_10.l suffix524 = some suffix524 := by decide +kernel

private theorem ok_root_1_4_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_1.l T3_1.l T4_4.l T5_10.r suffix524 = some suffix528 := by decide +kernel

private theorem ok_root_1_4_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_1.l T3_1.l T4_4.r T5_10.l suffix528 = some suffix528 := by decide +kernel

private theorem ok_root_1_4_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_1.l T3_1.l T4_4.r T5_10.r suffix528 = some suffix529 := by decide +kernel

private theorem ok_root_1_4_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_1.l T3_1.r T4_4.l T5_10.l suffix529 = some suffix529 := by decide +kernel

private theorem ok_root_1_4_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_1.l T3_1.r T4_4.l T5_10.r suffix529 = some suffix530 := by decide +kernel

private theorem ok_root_1_4_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_1.l T3_1.r T4_4.r T5_10.l suffix530 = some suffix530 := by decide +kernel

private theorem ok_root_1_4_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_1.l T3_1.r T4_4.r T5_10.r suffix530 = some suffix530 := by decide +kernel

private theorem ok_root_1_4_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_1.r T3_1.l T4_4.l T5_10.l suffix530 = some suffix538 := by decide +kernel

private theorem ok_root_1_4_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.l T5_10.r.l suffix539 = some suffix540 := by decide +kernel

private theorem ok_root_1_4_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.l T5_10.r.r suffix540 = some suffix541 := by decide +kernel

private theorem ok_root_1_4_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.r T5_10.r.l suffix541 = some suffix542 := by decide +kernel

private theorem ok_root_1_4_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.r T5_10.r.r suffix542 = some suffix543 := by decide +kernel

private theorem ok_root_1_4_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.l T5_10.r.l suffix543 = some suffix544 := by decide +kernel

private theorem ok_root_1_4_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.l T5_10.r.r suffix544 = some suffix573 := by decide +kernel

private theorem ok_root_1_4_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.r T5_10.r.l suffix573 = some suffix574 := by decide +kernel

private theorem ok_root_1_4_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.r T5_10.r.r suffix574 = some suffix591 := by decide +kernel

private theorem ok_root_1_4_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.l T5_10.r.l suffix591 = some suffix592 := by decide +kernel

private theorem ok_root_1_4_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.l T5_10.r.r suffix592 = some suffix593 := by decide +kernel

private theorem ok_root_1_4_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.r T5_10.r.l suffix593 = some suffix594 := by decide +kernel

private theorem ok_root_1_4_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.r T5_10.r.r suffix594 = some suffix595 := by decide +kernel

private theorem ok_root_1_4_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.l T5_10.r.l suffix595 = some suffix626 := by decide +kernel

private theorem ok_root_1_4_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.l T5_10.r.r suffix626 = some suffix659 := by decide +kernel

private theorem ok_root_1_4_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.r T5_10.r.l suffix659 = some suffix681 := by decide +kernel

private theorem ok_root_1_4_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.r T5_10.r.r suffix681 = some suffix714 := by decide +kernel

private theorem ok_root_1_4_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.l T5_10.r.l suffix714 = some suffix715 := by decide +kernel

private theorem ok_root_1_4_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.l T5_10.r.r suffix715 = some suffix716 := by decide +kernel

private theorem ok_root_1_4_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.r T5_10.r.l suffix716 = some suffix717 := by decide +kernel

private theorem ok_root_1_4_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.r T5_10.r.r suffix717 = some suffix718 := by decide +kernel

private theorem ok_root_1_4_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.l T5_10.r.l suffix718 = some suffix719 := by decide +kernel

private theorem ok_root_1_4_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.l T5_10.r.r suffix719 = some suffix720 := by decide +kernel

private theorem ok_root_1_4_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.r T5_10.r.l suffix720 = some suffix721 := by decide +kernel

private theorem ok_root_1_4_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.r T5_10.r.r suffix721 = some suffix734 := by decide +kernel

private theorem ok_root_1_4_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.l T5_10.r.l suffix734 = some suffix735 := by decide +kernel

private theorem ok_root_1_4_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.l T5_10.r.r suffix735 = some suffix736 := by decide +kernel

private theorem ok_root_1_4_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.r T5_10.r.l suffix736 = some suffix737 := by decide +kernel

private theorem ok_root_1_4_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.r T5_10.r.r suffix737 = some suffix738 := by decide +kernel

private theorem ok_root_1_4_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.l T5_10.r.l suffix738 = some suffix752 := by decide +kernel

private theorem ok_root_1_4_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.l T5_10.r.r suffix752 = some suffix784 := by decide +kernel

private theorem ok_root_1_4_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.r T5_10.r.l suffix784 = some suffix799 := by decide +kernel

private theorem ok_root_1_4_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.r T5_10.r.r suffix799 = some suffix832 := by decide +kernel

private theorem ok_root_1_4_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_1.r T3_1.l T4_4.l T5_10.r suffix538 = some suffix832 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_1.l T4_4.l T5_10.r suffix539 = some suffix832
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix540)
            · exact ok_root_1_4_10_b25_b0
            · exact ok_root_1_4_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
            · exact ok_root_1_4_10_b25_b2
            · exact ok_root_1_4_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
            · exact ok_root_1_4_10_b25_b4
            · exact ok_root_1_4_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
            · exact ok_root_1_4_10_b25_b6
            · exact ok_root_1_4_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
            · exact ok_root_1_4_10_b25_b8
            · exact ok_root_1_4_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
            · exact ok_root_1_4_10_b25_b10
            · exact ok_root_1_4_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
            · exact ok_root_1_4_10_b25_b12
            · exact ok_root_1_4_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix681)
            · exact ok_root_1_4_10_b25_b14
            · exact ok_root_1_4_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix718)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
            · exact ok_root_1_4_10_b25_b16
            · exact ok_root_1_4_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix717)
            · exact ok_root_1_4_10_b25_b18
            · exact ok_root_1_4_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix719)
            · exact ok_root_1_4_10_b25_b20
            · exact ok_root_1_4_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix721)
            · exact ok_root_1_4_10_b25_b22
            · exact ok_root_1_4_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
            · exact ok_root_1_4_10_b25_b24
            · exact ok_root_1_4_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_1_4_10_b25_b26
            · exact ok_root_1_4_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
            · exact ok_root_1_4_10_b25_b28
            · exact ok_root_1_4_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix799)
            · exact ok_root_1_4_10_b25_b30
            · exact ok_root_1_4_10_b25_b31

private theorem ok_root_1_4_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_1.r T3_1.l T4_4.r T5_10.l suffix832 = some suffix833 := by decide +kernel

private theorem ok_root_1_4_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_1.r T3_1.l T4_4.r T5_10.r suffix833 = some suffix893 := by decide +kernel

private theorem ok_root_1_4_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_1.r T3_1.r T4_4.l T5_10.l suffix893 = some suffix894 := by decide +kernel

private theorem ok_root_1_4_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_1.r T3_1.r T4_4.l T5_10.r suffix894 = some suffix1061 := by decide +kernel

private theorem ok_root_1_4_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_1.r T3_1.r T4_4.r T5_10.l suffix1061 = some suffix1061 := by decide +kernel

private theorem ok_root_1_4_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_1.r T3_1.r T4_4.r T5_10.r suffix1061 = some suffix1098 := by decide +kernel

private theorem ok_root_1_4_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_1.v).add T4_4.v).add T5_10.v) T1_8 T2_1 T3_1 T4_4 T5_10 suffix326 = some suffix1098 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_1 T4_4 T5_10 suffix327 = some suffix1098
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix524)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix328)
            · exact ok_root_1_4_10_b0
            · exact ok_root_1_4_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
            · exact ok_root_1_4_10_b2
            · exact ok_root_1_4_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
            · exact ok_root_1_4_10_b4
            · exact ok_root_1_4_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
            · exact ok_root_1_4_10_b6
            · exact ok_root_1_4_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix465)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix340)
            · exact ok_root_1_4_10_b8
            · exact ok_root_1_4_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix465)
            · exact ok_root_1_4_10_b10
            · exact ok_root_1_4_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_1_4_10_b12
            · exact ok_root_1_4_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
            · exact ok_root_1_4_10_b14
            · exact ok_root_1_4_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix529)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix524)
            · exact ok_root_1_4_10_b16
            · exact ok_root_1_4_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix528)
            · exact ok_root_1_4_10_b18
            · exact ok_root_1_4_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix529)
            · exact ok_root_1_4_10_b20
            · exact ok_root_1_4_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
            · exact ok_root_1_4_10_b22
            · exact ok_root_1_4_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix538)
            · exact ok_root_1_4_10_b24
            · exact ok_root_1_4_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix833)
            · exact ok_root_1_4_10_b26
            · exact ok_root_1_4_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
            · exact ok_root_1_4_10_b28
            · exact ok_root_1_4_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
            · exact ok_root_1_4_10_b30
            · exact ok_root_1_4_10_b31

private theorem ok_root_1_4_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_1.l T3_1.l T4_4.l T5_11.l suffix1099 = some suffix1103 := by decide +kernel

private theorem ok_root_1_4_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_1.l T3_1.l T4_4.l T5_11.r suffix1103 = some suffix1104 := by decide +kernel

private theorem ok_root_1_4_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_1.l T3_1.l T4_4.r T5_11.l suffix1104 = some suffix1104 := by decide +kernel

private theorem ok_root_1_4_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_1.l T3_1.l T4_4.r T5_11.r suffix1104 = some suffix1104 := by decide +kernel

private theorem ok_root_1_4_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_1.l T3_1.r T4_4.l T5_11.l suffix1104 = some suffix1106 := by decide +kernel

private theorem ok_root_1_4_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_1.l T3_1.r T4_4.l T5_11.r suffix1106 = some suffix1107 := by decide +kernel

private theorem ok_root_1_4_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_1.l T3_1.r T4_4.r T5_11.l suffix1107 = some suffix1107 := by decide +kernel

private theorem ok_root_1_4_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_1.l T3_1.r T4_4.r T5_11.r suffix1107 = some suffix1107 := by decide +kernel

private theorem ok_root_1_4_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_1.r T3_1.l T4_4.l T5_11.l suffix1107 = some suffix1228 := by decide +kernel

private theorem ok_root_1_4_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_1.r T3_1.l T4_4.l T5_11.r suffix1228 = some suffix1232 := by decide +kernel

private theorem ok_root_1_4_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_1.r T3_1.l T4_4.r T5_11.l suffix1232 = some suffix1236 := by decide +kernel

private theorem ok_root_1_4_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_1.r T3_1.l T4_4.r T5_11.r suffix1236 = some suffix1236 := by decide +kernel

private theorem ok_root_1_4_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_1.r T3_1.r T4_4.l T5_11.l suffix1236 = some suffix1345 := by decide +kernel

private theorem ok_root_1_4_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_1.r T3_1.r T4_4.l T5_11.r suffix1345 = some suffix1351 := by decide +kernel

private theorem ok_root_1_4_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_1.r T3_1.r T4_4.r T5_11.l suffix1351 = some suffix1354 := by decide +kernel

private theorem ok_root_1_4_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_1.r T3_1.r T4_4.r T5_11.r suffix1354 = some suffix1355 := by decide +kernel

private theorem ok_root_1_4_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_1.l T3_1.l T4_4.l T5_11.l suffix1355 = some suffix1356 := by decide +kernel

private theorem ok_root_1_4_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_1.l T3_1.l T4_4.l T5_11.r suffix1356 = some suffix1357 := by decide +kernel

private theorem ok_root_1_4_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_1.l T3_1.l T4_4.r T5_11.l suffix1357 = some suffix1358 := by decide +kernel

private theorem ok_root_1_4_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_1.l T3_1.l T4_4.r T5_11.r suffix1358 = some suffix1359 := by decide +kernel

private theorem ok_root_1_4_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_1.l T3_1.r T4_4.l T5_11.l suffix1359 = some suffix1364 := by decide +kernel

private theorem ok_root_1_4_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_1.l T3_1.r T4_4.l T5_11.r suffix1364 = some suffix1365 := by decide +kernel

private theorem ok_root_1_4_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_1.l T3_1.r T4_4.r T5_11.l suffix1365 = some suffix1366 := by decide +kernel

private theorem ok_root_1_4_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_1.l T3_1.r T4_4.r T5_11.r suffix1366 = some suffix1367 := by decide +kernel

private theorem ok_root_1_4_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.l T5_11.l.l suffix1368 = some suffix1369 := by decide +kernel

private theorem ok_root_1_4_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.l T5_11.l.r suffix1369 = some suffix1370 := by decide +kernel

private theorem ok_root_1_4_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.r T5_11.l.l suffix1370 = some suffix1371 := by decide +kernel

private theorem ok_root_1_4_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.l.l T4_4.l.r T5_11.l.r suffix1371 = some suffix1372 := by decide +kernel

private theorem ok_root_1_4_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.l T5_11.l.l suffix1372 = some suffix1373 := by decide +kernel

private theorem ok_root_1_4_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.l T5_11.l.r suffix1373 = some suffix1374 := by decide +kernel

private theorem ok_root_1_4_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.r T5_11.l.l suffix1374 = some suffix1401 := by decide +kernel

private theorem ok_root_1_4_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.l.r T4_4.l.r T5_11.l.r suffix1401 = some suffix1423 := by decide +kernel

private theorem ok_root_1_4_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.l T5_11.l.l suffix1423 = some suffix1424 := by decide +kernel

private theorem ok_root_1_4_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.l T5_11.l.r suffix1424 = some suffix1425 := by decide +kernel

private theorem ok_root_1_4_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.r T5_11.l.l suffix1425 = some suffix1426 := by decide +kernel

private theorem ok_root_1_4_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.l.l T4_4.l.r T5_11.l.r suffix1426 = some suffix1427 := by decide +kernel

private theorem ok_root_1_4_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.l T5_11.l.l suffix1427 = some suffix1460 := by decide +kernel

private theorem ok_root_1_4_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.l T5_11.l.r suffix1460 = some suffix1493 := by decide +kernel

private theorem ok_root_1_4_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.r T5_11.l.l suffix1493 = some suffix1526 := by decide +kernel

private theorem ok_root_1_4_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.l.r T4_4.l.r T5_11.l.r suffix1526 = some suffix1559 := by decide +kernel

private theorem ok_root_1_4_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.l T5_11.l.l suffix1559 = some suffix1560 := by decide +kernel

private theorem ok_root_1_4_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.l T5_11.l.r suffix1560 = some suffix1561 := by decide +kernel

private theorem ok_root_1_4_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.r T5_11.l.l suffix1561 = some suffix1562 := by decide +kernel

private theorem ok_root_1_4_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.l.l T4_4.l.r T5_11.l.r suffix1562 = some suffix1563 := by decide +kernel

private theorem ok_root_1_4_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.l T5_11.l.l suffix1563 = some suffix1564 := by decide +kernel

private theorem ok_root_1_4_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.l T5_11.l.r suffix1564 = some suffix1587 := by decide +kernel

private theorem ok_root_1_4_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.r T5_11.l.l suffix1587 = some suffix1617 := by decide +kernel

private theorem ok_root_1_4_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.l.r T4_4.l.r T5_11.l.r suffix1617 = some suffix1618 := by decide +kernel

private theorem ok_root_1_4_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.l T5_11.l.l suffix1618 = some suffix1619 := by decide +kernel

private theorem ok_root_1_4_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.l T5_11.l.r suffix1619 = some suffix1620 := by decide +kernel

private theorem ok_root_1_4_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.r T5_11.l.l suffix1620 = some suffix1621 := by decide +kernel

private theorem ok_root_1_4_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.l.l T4_4.l.r T5_11.l.r suffix1621 = some suffix1622 := by decide +kernel

private theorem ok_root_1_4_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.l T5_11.l.l suffix1622 = some suffix1655 := by decide +kernel

private theorem ok_root_1_4_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.l T5_11.l.r suffix1655 = some suffix1687 := by decide +kernel

private theorem ok_root_1_4_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.r T5_11.l.l suffix1687 = some suffix1720 := by decide +kernel

private theorem ok_root_1_4_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.l.r T4_4.l.r T5_11.l.r suffix1720 = some suffix1753 := by decide +kernel

private theorem ok_root_1_4_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_1.r T3_1.l T4_4.l T5_11.l suffix1367 = some suffix1753 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_1.l T4_4.l T5_11.l suffix1368 = some suffix1753
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1559)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_1_4_11_b24_b0
            · exact ok_root_1_4_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
            · exact ok_root_1_4_11_b24_b2
            · exact ok_root_1_4_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1373)
            · exact ok_root_1_4_11_b24_b4
            · exact ok_root_1_4_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
            · exact ok_root_1_4_11_b24_b6
            · exact ok_root_1_4_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_1_4_11_b24_b8
            · exact ok_root_1_4_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
            · exact ok_root_1_4_11_b24_b10
            · exact ok_root_1_4_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
            · exact ok_root_1_4_11_b24_b12
            · exact ok_root_1_4_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1526)
            · exact ok_root_1_4_11_b24_b14
            · exact ok_root_1_4_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1560)
            · exact ok_root_1_4_11_b24_b16
            · exact ok_root_1_4_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1562)
            · exact ok_root_1_4_11_b24_b18
            · exact ok_root_1_4_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1564)
            · exact ok_root_1_4_11_b24_b20
            · exact ok_root_1_4_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
            · exact ok_root_1_4_11_b24_b22
            · exact ok_root_1_4_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
            · exact ok_root_1_4_11_b24_b24
            · exact ok_root_1_4_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
            · exact ok_root_1_4_11_b24_b26
            · exact ok_root_1_4_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1655)
            · exact ok_root_1_4_11_b24_b28
            · exact ok_root_1_4_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_1_4_11_b24_b30
            · exact ok_root_1_4_11_b24_b31

private theorem ok_root_1_4_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_1.r T3_1.l T4_4.l T5_11.r suffix1753 = some suffix1845 := by decide +kernel

private theorem ok_root_1_4_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_1.r T3_1.l T4_4.r T5_11.l suffix1845 = some suffix2002 := by decide +kernel

private theorem ok_root_1_4_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_1.r T3_1.l T4_4.r T5_11.r suffix2002 = some suffix2036 := by decide +kernel

private theorem ok_root_1_4_11_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.r.l T4_4.l.l T5_11.l.l suffix2037 = some suffix2062 := by decide +kernel

private theorem ok_root_1_4_11_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.r.l T4_4.l.l T5_11.l.r suffix2062 = some suffix2063 := by decide +kernel

private theorem ok_root_1_4_11_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.r.l T4_4.l.r T5_11.l.l suffix2063 = some suffix2078 := by decide +kernel

private theorem ok_root_1_4_11_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.r.l T4_4.l.r T5_11.l.r suffix2078 = some suffix2094 := by decide +kernel

private theorem ok_root_1_4_11_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.r.r T4_4.l.l T5_11.l.l suffix2094 = some suffix2095 := by decide +kernel

private theorem ok_root_1_4_11_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.r.r T4_4.l.l T5_11.l.r suffix2095 = some suffix2096 := by decide +kernel

private theorem ok_root_1_4_11_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.l T3_1.r.r T4_4.l.r T5_11.l.l suffix2096 = some suffix2097 := by decide +kernel

private theorem ok_root_1_4_11_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.l T3_1.r.r T4_4.l.r T5_11.l.r suffix2097 = some suffix2098 := by decide +kernel

private theorem ok_root_1_4_11_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.r.l T4_4.l.l T5_11.l.l suffix2098 = some suffix2131 := by decide +kernel

private theorem ok_root_1_4_11_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.r.l T4_4.l.l T5_11.l.r suffix2131 = some suffix2164 := by decide +kernel

private theorem ok_root_1_4_11_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.r.l T4_4.l.r T5_11.l.l suffix2164 = some suffix2197 := by decide +kernel

private theorem ok_root_1_4_11_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.r.l T4_4.l.r T5_11.l.r suffix2197 = some suffix2230 := by decide +kernel

private theorem ok_root_1_4_11_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.r.r T4_4.l.l T5_11.l.l suffix2230 = some suffix2251 := by decide +kernel

private theorem ok_root_1_4_11_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.r.r T4_4.l.l T5_11.l.r suffix2251 = some suffix2272 := by decide +kernel

private theorem ok_root_1_4_11_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_1.r.r T3_1.r.r T4_4.l.r T5_11.l.l suffix2272 = some suffix2296 := by decide +kernel

private theorem ok_root_1_4_11_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_1.r.r T3_1.r.r T4_4.l.r T5_11.l.r suffix2296 = some suffix2322 := by decide +kernel

private theorem ok_root_1_4_11_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.r.l T4_4.l.l T5_11.l.l suffix2322 = some suffix2323 := by decide +kernel

private theorem ok_root_1_4_11_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.r.l T4_4.l.l T5_11.l.r suffix2323 = some suffix2324 := by decide +kernel

private theorem ok_root_1_4_11_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.r.l T4_4.l.r T5_11.l.l suffix2324 = some suffix2345 := by decide +kernel

private theorem ok_root_1_4_11_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.r.l T4_4.l.r T5_11.l.r suffix2345 = some suffix2346 := by decide +kernel

private theorem ok_root_1_4_11_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.r.r T4_4.l.l T5_11.l.l suffix2346 = some suffix2347 := by decide +kernel

private theorem ok_root_1_4_11_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.r.r T4_4.l.l T5_11.l.r suffix2347 = some suffix2348 := by decide +kernel

private theorem ok_root_1_4_11_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.l T3_1.r.r T4_4.l.r T5_11.l.l suffix2348 = some suffix2349 := by decide +kernel

private theorem ok_root_1_4_11_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.l T3_1.r.r T4_4.l.r T5_11.l.r suffix2349 = some suffix2350 := by decide +kernel

private theorem ok_root_1_4_11_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.r.l T4_4.l.l T5_11.l.l suffix2350 = some suffix2381 := by decide +kernel

private theorem ok_root_1_4_11_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.r.l T4_4.l.l T5_11.l.r suffix2381 = some suffix2414 := by decide +kernel

private theorem ok_root_1_4_11_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.r.l T4_4.l.r T5_11.l.l suffix2414 = some suffix2447 := by decide +kernel

private theorem ok_root_1_4_11_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.r.l T4_4.l.r T5_11.l.r suffix2447 = some suffix2480 := by decide +kernel

private theorem ok_root_1_4_11_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.r.r T4_4.l.l T5_11.l.l suffix2480 = some suffix2481 := by decide +kernel

private theorem ok_root_1_4_11_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.r.r T4_4.l.l T5_11.l.r suffix2481 = some suffix2482 := by decide +kernel

private theorem ok_root_1_4_11_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_1.r.r T3_1.r.r T4_4.l.r T5_11.l.l suffix2482 = some suffix2508 := by decide +kernel

private theorem ok_root_1_4_11_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_1.r.r T3_1.r.r T4_4.l.r T5_11.l.r suffix2508 = some suffix2541 := by decide +kernel

private theorem ok_root_1_4_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_1.r T3_1.r T4_4.l T5_11.l suffix2036 = some suffix2541 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_1.r T4_4.l T5_11.l suffix2037 = some suffix2541
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2322)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2098)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2062)
            · exact ok_root_1_4_11_b28_b0
            · exact ok_root_1_4_11_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2078)
            · exact ok_root_1_4_11_b28_b2
            · exact ok_root_1_4_11_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2095)
            · exact ok_root_1_4_11_b28_b4
            · exact ok_root_1_4_11_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2097)
            · exact ok_root_1_4_11_b28_b6
            · exact ok_root_1_4_11_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
            · exact ok_root_1_4_11_b28_b8
            · exact ok_root_1_4_11_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2197)
            · exact ok_root_1_4_11_b28_b10
            · exact ok_root_1_4_11_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
            · exact ok_root_1_4_11_b28_b12
            · exact ok_root_1_4_11_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2296)
            · exact ok_root_1_4_11_b28_b14
            · exact ok_root_1_4_11_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2350)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
            · exact ok_root_1_4_11_b28_b16
            · exact ok_root_1_4_11_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2345)
            · exact ok_root_1_4_11_b28_b18
            · exact ok_root_1_4_11_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
            · exact ok_root_1_4_11_b28_b20
            · exact ok_root_1_4_11_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2349)
            · exact ok_root_1_4_11_b28_b22
            · exact ok_root_1_4_11_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2480)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2381)
            · exact ok_root_1_4_11_b28_b24
            · exact ok_root_1_4_11_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2447)
            · exact ok_root_1_4_11_b28_b26
            · exact ok_root_1_4_11_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2481)
            · exact ok_root_1_4_11_b28_b28
            · exact ok_root_1_4_11_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
            · exact ok_root_1_4_11_b28_b30
            · exact ok_root_1_4_11_b28_b31

private theorem ok_root_1_4_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_1.r T3_1.r T4_4.l T5_11.r suffix2541 = some suffix2668 := by decide +kernel

private theorem ok_root_1_4_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_1.r T3_1.r T4_4.r T5_11.l suffix2668 = some suffix2881 := by decide +kernel

private theorem ok_root_1_4_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_1.r T3_1.r T4_4.r T5_11.r suffix2881 = some suffix2924 := by decide +kernel

private theorem ok_root_1_4_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_1.v).add T4_4.v).add T5_11.v) T1_8 T2_1 T3_1 T4_4 T5_11 suffix1098 = some suffix2924 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_1 T4_4 T5_11 suffix1099 = some suffix2924
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
            · exact ok_root_1_4_11_b0
            · exact ok_root_1_4_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
            · exact ok_root_1_4_11_b2
            · exact ok_root_1_4_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_1_4_11_b4
            · exact ok_root_1_4_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
            · exact ok_root_1_4_11_b6
            · exact ok_root_1_4_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1236)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1228)
            · exact ok_root_1_4_11_b8
            · exact ok_root_1_4_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1236)
            · exact ok_root_1_4_11_b10
            · exact ok_root_1_4_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
            · exact ok_root_1_4_11_b12
            · exact ok_root_1_4_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
            · exact ok_root_1_4_11_b14
            · exact ok_root_1_4_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1356)
            · exact ok_root_1_4_11_b16
            · exact ok_root_1_4_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1358)
            · exact ok_root_1_4_11_b18
            · exact ok_root_1_4_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1364)
            · exact ok_root_1_4_11_b20
            · exact ok_root_1_4_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1366)
            · exact ok_root_1_4_11_b22
            · exact ok_root_1_4_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2036)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1753)
            · exact ok_root_1_4_11_b24
            · exact ok_root_1_4_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2002)
            · exact ok_root_1_4_11_b26
            · exact ok_root_1_4_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2541)
            · exact ok_root_1_4_11_b28
            · exact ok_root_1_4_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2881)
            · exact ok_root_1_4_11_b30
            · exact ok_root_1_4_11_b31

private theorem ok_root_1_4 : run_root_1 T4_4 suffix319 = some suffix2924 := by
  have h12 : allH [] run_root_1_4 suffix2924 = some suffix2924 := rfl
  have h11 := prepend (f := run_root_1_4) ok_root_1_4_11 h12
  have h10 := prepend (f := run_root_1_4) ok_root_1_4_10 h11
  have h9 := prepend (f := run_root_1_4) ok_root_1_4_9 h10
  have h8 := prepend (f := run_root_1_4) ok_root_1_4_8 h9
  have h7 := prepend (f := run_root_1_4) ok_root_1_4_7 h8
  have h6 := prepend (f := run_root_1_4) ok_root_1_4_6 h7
  have h5 := prepend (f := run_root_1_4) ok_root_1_4_5 h6
  have h4 := prepend (f := run_root_1_4) ok_root_1_4_4 h5
  have h3 := prepend (f := run_root_1_4) ok_root_1_4_3 h4
  have h2 := prepend (f := run_root_1_4) ok_root_1_4_2 h3
  have h1 := prepend (f := run_root_1_4) ok_root_1_4_1 h2
  have h0 := prepend (f := run_root_1_4) ok_root_1_4_0 h1
  exact h0

private theorem ok_root_1_5 : run_root_1 T4_5 suffix2924 = some suffix2928 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix2928 = some suffix2928 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix2928 = some suffix2928 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix2928 = some suffix2930 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix2930 = some suffix2982 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix2982 = some suffix2998 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix2998 = some suffix2999 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix58 = some suffix2999 := by
  have h12 : allH [] run_root_1 suffix2999 = some suffix2999 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_1.v).add T3_2.v).add v.v) T1_8 T2_1 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix2999 = some suffix3003 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix3003 = some suffix3006 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix3006 = some suffix3007 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix3007 = some suffix3018 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix3018 = some suffix3048 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix3048 = some suffix3049 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix3049 = some suffix3049 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix3049 = some suffix3049 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix3049 = some suffix3051 := by decide +kernel

private noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_2.v).add T4_9.v).add v.v) T1_8 T2_1 T3_2 T4_9 v

private theorem ok_root_2_9_0 : run_root_2_9 T5_0 suffix3051 = some suffix3051 := by decide +kernel

private theorem ok_root_2_9_1 : run_root_2_9 T5_1 suffix3051 = some suffix3051 := by decide +kernel

private theorem ok_root_2_9_2 : run_root_2_9 T5_2 suffix3051 = some suffix3051 := by decide +kernel

private theorem ok_root_2_9_3 : run_root_2_9 T5_3 suffix3051 = some suffix3051 := by decide +kernel

private theorem ok_root_2_9_4 : run_root_2_9 T5_4 suffix3051 = some suffix3051 := by decide +kernel

private theorem ok_root_2_9_5 : run_root_2_9 T5_5 suffix3051 = some suffix3051 := by decide +kernel

private theorem ok_root_2_9_6 : run_root_2_9 T5_6 suffix3051 = some suffix3051 := by decide +kernel

private theorem ok_root_2_9_7 : run_root_2_9 T5_7 suffix3051 = some suffix3052 := by decide +kernel

private theorem ok_root_2_9_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.l T4_9.l T5_8.l suffix3053 = some suffix3056 := by decide +kernel

private theorem ok_root_2_9_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.l T4_9.l T5_8.r suffix3056 = some suffix3073 := by decide +kernel

private theorem ok_root_2_9_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.l T4_9.r T5_8.l suffix3073 = some suffix3090 := by decide +kernel

private theorem ok_root_2_9_8_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.l.l T4_9.r.l T5_8.r.l suffix3091 = some suffix3092 := by decide +kernel

private theorem ok_root_2_9_8_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.l.l T4_9.r.l T5_8.r.r suffix3092 = some suffix3103 := by decide +kernel

private theorem ok_root_2_9_8_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.l.l T4_9.r.r T5_8.r.l suffix3103 = some suffix3104 := by decide +kernel

private theorem ok_root_2_9_8_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.l.l T4_9.r.r T5_8.r.r suffix3104 = some suffix3117 := by decide +kernel

private theorem ok_root_2_9_8_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.l.r T4_9.r.l T5_8.r.l suffix3117 = some suffix3141 := by decide +kernel

private theorem ok_root_2_9_8_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.l.r T4_9.r.l T5_8.r.r suffix3141 = some suffix3163 := by decide +kernel

private theorem ok_root_2_9_8_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.l.r T4_9.r.r T5_8.r.l suffix3163 = some suffix3196 := by decide +kernel

private theorem ok_root_2_9_8_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.l.r T4_9.r.r T5_8.r.r suffix3196 = some suffix3228 := by decide +kernel

private theorem ok_root_2_9_8_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.l.l T4_9.r.l T5_8.r.l suffix3228 = some suffix3248 := by decide +kernel

private theorem ok_root_2_9_8_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.l.l T4_9.r.l T5_8.r.r suffix3248 = some suffix3249 := by decide +kernel

private theorem ok_root_2_9_8_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.l.l T4_9.r.r T5_8.r.l suffix3249 = some suffix3273 := by decide +kernel

private theorem ok_root_2_9_8_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.l.l T4_9.r.r T5_8.r.r suffix3273 = some suffix3274 := by decide +kernel

private theorem ok_root_2_9_8_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.l.r T4_9.r.l T5_8.r.l suffix3274 = some suffix3298 := by decide +kernel

private theorem ok_root_2_9_8_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.l.r T4_9.r.l T5_8.r.r suffix3298 = some suffix3331 := by decide +kernel

private theorem ok_root_2_9_8_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.l.r T4_9.r.r T5_8.r.l suffix3331 = some suffix3361 := by decide +kernel

private theorem ok_root_2_9_8_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.l.r T4_9.r.r T5_8.r.r suffix3361 = some suffix3394 := by decide +kernel

private theorem ok_root_2_9_8_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.l.l T4_9.r.l T5_8.r.l suffix3394 = some suffix3395 := by decide +kernel

private theorem ok_root_2_9_8_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.l.l T4_9.r.l T5_8.r.r suffix3395 = some suffix3396 := by decide +kernel

private theorem ok_root_2_9_8_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.l.l T4_9.r.r T5_8.r.l suffix3396 = some suffix3425 := by decide +kernel

private theorem ok_root_2_9_8_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.l.l T4_9.r.r T5_8.r.r suffix3425 = some suffix3445 := by decide +kernel

private theorem ok_root_2_9_8_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.l.r T4_9.r.l T5_8.r.l suffix3445 = some suffix3464 := by decide +kernel

private theorem ok_root_2_9_8_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.l.r T4_9.r.l T5_8.r.r suffix3464 = some suffix3484 := by decide +kernel

private theorem ok_root_2_9_8_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.l.r T4_9.r.r T5_8.r.l suffix3484 = some suffix3517 := by decide +kernel

private theorem ok_root_2_9_8_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.l.r T4_9.r.r T5_8.r.r suffix3517 = some suffix3550 := by decide +kernel

private theorem ok_root_2_9_8_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.l.l T4_9.r.l T5_8.r.l suffix3550 = some suffix3558 := by decide +kernel

private theorem ok_root_2_9_8_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.l.l T4_9.r.l T5_8.r.r suffix3558 = some suffix3559 := by decide +kernel

private theorem ok_root_2_9_8_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.l.l T4_9.r.r T5_8.r.l suffix3559 = some suffix3581 := by decide +kernel

private theorem ok_root_2_9_8_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.l.l T4_9.r.r T5_8.r.r suffix3581 = some suffix3614 := by decide +kernel

private theorem ok_root_2_9_8_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.l.r T4_9.r.l T5_8.r.l suffix3614 = some suffix3635 := by decide +kernel

private theorem ok_root_2_9_8_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.l.r T4_9.r.l T5_8.r.r suffix3635 = some suffix3668 := by decide +kernel

private theorem ok_root_2_9_8_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.l.r T4_9.r.r T5_8.r.l suffix3668 = some suffix3700 := by decide +kernel

private theorem ok_root_2_9_8_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.l.r T4_9.r.r T5_8.r.r suffix3700 = some suffix3733 := by decide +kernel

private theorem ok_root_2_9_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.l T4_9.r T5_8.r suffix3090 = some suffix3733 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_1.l T3_2.l T4_9.r T5_8.r suffix3091 = some suffix3733
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3394)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3092)
            · exact ok_root_2_9_8_b3_b0
            · exact ok_root_2_9_8_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
            · exact ok_root_2_9_8_b3_b2
            · exact ok_root_2_9_8_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3141)
            · exact ok_root_2_9_8_b3_b4
            · exact ok_root_2_9_8_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3196)
            · exact ok_root_2_9_8_b3_b6
            · exact ok_root_2_9_8_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3248)
            · exact ok_root_2_9_8_b3_b8
            · exact ok_root_2_9_8_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
            · exact ok_root_2_9_8_b3_b10
            · exact ok_root_2_9_8_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3298)
            · exact ok_root_2_9_8_b3_b12
            · exact ok_root_2_9_8_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3361)
            · exact ok_root_2_9_8_b3_b14
            · exact ok_root_2_9_8_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3550)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3445)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3395)
            · exact ok_root_2_9_8_b3_b16
            · exact ok_root_2_9_8_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3425)
            · exact ok_root_2_9_8_b3_b18
            · exact ok_root_2_9_8_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3464)
            · exact ok_root_2_9_8_b3_b20
            · exact ok_root_2_9_8_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3517)
            · exact ok_root_2_9_8_b3_b22
            · exact ok_root_2_9_8_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3558)
            · exact ok_root_2_9_8_b3_b24
            · exact ok_root_2_9_8_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3581)
            · exact ok_root_2_9_8_b3_b26
            · exact ok_root_2_9_8_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
            · exact ok_root_2_9_8_b3_b28
            · exact ok_root_2_9_8_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
            · exact ok_root_2_9_8_b3_b30
            · exact ok_root_2_9_8_b3_b31

private theorem ok_root_2_9_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.r T4_9.l T5_8.l suffix3733 = some suffix3734 := by decide +kernel

private theorem ok_root_2_9_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.r T4_9.l T5_8.r suffix3734 = some suffix3735 := by decide +kernel

private theorem ok_root_2_9_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.r T4_9.r T5_8.l suffix3735 = some suffix3742 := by decide +kernel

private theorem ok_root_2_9_8_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_9.r.l T5_8.r.l suffix3743 = some suffix3749 := by decide +kernel

private theorem ok_root_2_9_8_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_9.r.l T5_8.r.r suffix3749 = some suffix3762 := by decide +kernel

private theorem ok_root_2_9_8_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_9.r.r T5_8.r.l suffix3762 = some suffix3782 := by decide +kernel

private theorem ok_root_2_9_8_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_9.r.r T5_8.r.r suffix3782 = some suffix3811 := by decide +kernel

private theorem ok_root_2_9_8_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_9.r.l T5_8.r.l suffix3811 = some suffix3812 := by decide +kernel

private theorem ok_root_2_9_8_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_9.r.l T5_8.r.r suffix3812 = some suffix3813 := by decide +kernel

private theorem ok_root_2_9_8_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_9.r.r T5_8.r.l suffix3813 = some suffix3814 := by decide +kernel

private theorem ok_root_2_9_8_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_9.r.r T5_8.r.r suffix3814 = some suffix3821 := by decide +kernel

private theorem ok_root_2_9_8_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_9.r.l T5_8.r.l suffix3821 = some suffix3822 := by decide +kernel

private theorem ok_root_2_9_8_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_9.r.l T5_8.r.r suffix3822 = some suffix3851 := by decide +kernel

private theorem ok_root_2_9_8_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_9.r.r T5_8.r.l suffix3851 = some suffix3873 := by decide +kernel

private theorem ok_root_2_9_8_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_9.r.r T5_8.r.r suffix3873 = some suffix3906 := by decide +kernel

private theorem ok_root_2_9_8_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_9.r.l T5_8.r.l suffix3906 = some suffix3907 := by decide +kernel

private theorem ok_root_2_9_8_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_9.r.l T5_8.r.r suffix3907 = some suffix3914 := by decide +kernel

private theorem ok_root_2_9_8_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_9.r.r T5_8.r.l suffix3914 = some suffix3915 := by decide +kernel

private theorem ok_root_2_9_8_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_9.r.r T5_8.r.r suffix3915 = some suffix3940 := by decide +kernel

private theorem ok_root_2_9_8_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_9.r.l T5_8.r.l suffix3940 = some suffix3941 := by decide +kernel

private theorem ok_root_2_9_8_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_9.r.l T5_8.r.r suffix3941 = some suffix3955 := by decide +kernel

private theorem ok_root_2_9_8_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_9.r.r T5_8.r.l suffix3955 = some suffix3986 := by decide +kernel

private theorem ok_root_2_9_8_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_9.r.r T5_8.r.r suffix3986 = some suffix4019 := by decide +kernel

private theorem ok_root_2_9_8_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_9.r.l T5_8.r.l suffix4019 = some suffix4020 := by decide +kernel

private theorem ok_root_2_9_8_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_9.r.l T5_8.r.r suffix4020 = some suffix4021 := by decide +kernel

private theorem ok_root_2_9_8_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_9.r.r T5_8.r.l suffix4021 = some suffix4029 := by decide +kernel

private theorem ok_root_2_9_8_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_9.r.r T5_8.r.r suffix4029 = some suffix4053 := by decide +kernel

private theorem ok_root_2_9_8_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_9.r.l T5_8.r.l suffix4053 = some suffix4054 := by decide +kernel

private theorem ok_root_2_9_8_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_9.r.l T5_8.r.r suffix4054 = some suffix4084 := by decide +kernel

private theorem ok_root_2_9_8_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_9.r.r T5_8.r.l suffix4084 = some suffix4117 := by decide +kernel

private theorem ok_root_2_9_8_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_9.r.r T5_8.r.r suffix4117 = some suffix4150 := by decide +kernel

private theorem ok_root_2_9_8_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_9.r.l T5_8.r.l suffix4150 = some suffix4151 := by decide +kernel

private theorem ok_root_2_9_8_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_9.r.l T5_8.r.r suffix4151 = some suffix4152 := by decide +kernel

private theorem ok_root_2_9_8_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_9.r.r T5_8.r.l suffix4152 = some suffix4153 := by decide +kernel

private theorem ok_root_2_9_8_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_9.r.r T5_8.r.r suffix4153 = some suffix4186 := by decide +kernel

private theorem ok_root_2_9_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.r T4_9.r T5_8.r suffix3742 = some suffix4186 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_1.l T3_2.r T4_9.r T5_8.r suffix3743 = some suffix4186
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3940)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3821)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3749)
            · exact ok_root_2_9_8_b7_b0
            · exact ok_root_2_9_8_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3782)
            · exact ok_root_2_9_8_b7_b2
            · exact ok_root_2_9_8_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3812)
            · exact ok_root_2_9_8_b7_b4
            · exact ok_root_2_9_8_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
            · exact ok_root_2_9_8_b7_b6
            · exact ok_root_2_9_8_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3906)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3822)
            · exact ok_root_2_9_8_b7_b8
            · exact ok_root_2_9_8_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
            · exact ok_root_2_9_8_b7_b10
            · exact ok_root_2_9_8_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3907)
            · exact ok_root_2_9_8_b7_b12
            · exact ok_root_2_9_8_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3915)
            · exact ok_root_2_9_8_b7_b14
            · exact ok_root_2_9_8_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3941)
            · exact ok_root_2_9_8_b7_b16
            · exact ok_root_2_9_8_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3986)
            · exact ok_root_2_9_8_b7_b18
            · exact ok_root_2_9_8_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4020)
            · exact ok_root_2_9_8_b7_b20
            · exact ok_root_2_9_8_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4029)
            · exact ok_root_2_9_8_b7_b22
            · exact ok_root_2_9_8_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4054)
            · exact ok_root_2_9_8_b7_b24
            · exact ok_root_2_9_8_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
            · exact ok_root_2_9_8_b7_b26
            · exact ok_root_2_9_8_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4151)
            · exact ok_root_2_9_8_b7_b28
            · exact ok_root_2_9_8_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4153)
            · exact ok_root_2_9_8_b7_b30
            · exact ok_root_2_9_8_b7_b31

private theorem ok_root_2_9_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.l T4_9.l T5_8.l suffix4186 = some suffix4186 := by decide +kernel

private theorem ok_root_2_9_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.l T4_9.l T5_8.r suffix4186 = some suffix4187 := by decide +kernel

private theorem ok_root_2_9_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.l T4_9.r T5_8.l suffix4187 = some suffix4188 := by decide +kernel

private theorem ok_root_2_9_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.l T4_9.r T5_8.r suffix4188 = some suffix4334 := by decide +kernel

private theorem ok_root_2_9_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.r T4_9.l T5_8.l suffix4334 = some suffix4334 := by decide +kernel

private theorem ok_root_2_9_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.r T4_9.l T5_8.r suffix4334 = some suffix4335 := by decide +kernel

private theorem ok_root_2_9_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.r T4_9.r T5_8.l suffix4335 = some suffix4336 := by decide +kernel

private theorem ok_root_2_9_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.r T4_9.r T5_8.r suffix4336 = some suffix4501 := by decide +kernel

private theorem ok_root_2_9_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.l T4_9.l T5_8.l suffix4501 = some suffix4502 := by decide +kernel

private theorem ok_root_2_9_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.l T4_9.l T5_8.r suffix4502 = some suffix4503 := by decide +kernel

private theorem ok_root_2_9_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.l T4_9.r T5_8.l suffix4503 = some suffix4508 := by decide +kernel

private theorem ok_root_2_9_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.l T4_9.r T5_8.r suffix4508 = some suffix4622 := by decide +kernel

private theorem ok_root_2_9_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.r T4_9.l T5_8.l suffix4622 = some suffix4622 := by decide +kernel

private theorem ok_root_2_9_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.r T4_9.l T5_8.r suffix4622 = some suffix4623 := by decide +kernel

private theorem ok_root_2_9_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.r T4_9.r T5_8.l suffix4623 = some suffix4626 := by decide +kernel

private theorem ok_root_2_9_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.r T4_9.r T5_8.r suffix4626 = some suffix4769 := by decide +kernel

private theorem ok_root_2_9_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.l T4_9.l T5_8.l suffix4769 = some suffix4769 := by decide +kernel

private theorem ok_root_2_9_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.l T4_9.l T5_8.r suffix4769 = some suffix4770 := by decide +kernel

private theorem ok_root_2_9_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.l T4_9.r T5_8.l suffix4770 = some suffix4771 := by decide +kernel

private theorem ok_root_2_9_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.l T4_9.r T5_8.r suffix4771 = some suffix4807 := by decide +kernel

private theorem ok_root_2_9_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.r T4_9.l T5_8.l suffix4807 = some suffix4807 := by decide +kernel

private theorem ok_root_2_9_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.r T4_9.l T5_8.r suffix4807 = some suffix4808 := by decide +kernel

private theorem ok_root_2_9_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.r T4_9.r T5_8.l suffix4808 = some suffix4809 := by decide +kernel

private theorem ok_root_2_9_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.r T4_9.r T5_8.r suffix4809 = some suffix4890 := by decide +kernel

private theorem ok_root_2_9_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_2.v).add T4_9.v).add T5_8.v) T1_8 T2_1 T3_2 T4_9 T5_8 suffix3052 = some suffix4890 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_2 T4_9 T5_8 suffix3053 = some suffix4890
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4501)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4186)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3733)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3056)
            · exact ok_root_2_9_8_b0
            · exact ok_root_2_9_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3090)
            · exact ok_root_2_9_8_b2
            · exact ok_root_2_9_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3734)
            · exact ok_root_2_9_8_b4
            · exact ok_root_2_9_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3742)
            · exact ok_root_2_9_8_b6
            · exact ok_root_2_9_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4186)
            · exact ok_root_2_9_8_b8
            · exact ok_root_2_9_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4188)
            · exact ok_root_2_9_8_b10
            · exact ok_root_2_9_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
            · exact ok_root_2_9_8_b12
            · exact ok_root_2_9_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4336)
            · exact ok_root_2_9_8_b14
            · exact ok_root_2_9_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4769)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4622)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4502)
            · exact ok_root_2_9_8_b16
            · exact ok_root_2_9_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4508)
            · exact ok_root_2_9_8_b18
            · exact ok_root_2_9_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4622)
            · exact ok_root_2_9_8_b20
            · exact ok_root_2_9_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4626)
            · exact ok_root_2_9_8_b22
            · exact ok_root_2_9_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4807)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4769)
            · exact ok_root_2_9_8_b24
            · exact ok_root_2_9_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
            · exact ok_root_2_9_8_b26
            · exact ok_root_2_9_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4807)
            · exact ok_root_2_9_8_b28
            · exact ok_root_2_9_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4809)
            · exact ok_root_2_9_8_b30
            · exact ok_root_2_9_8_b31

private theorem ok_root_2_9_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.l T4_9.l T5_9.l suffix4891 = some suffix4895 := by decide +kernel

private theorem ok_root_2_9_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.l T4_9.l T5_9.r suffix4895 = some suffix4895 := by decide +kernel

private theorem ok_root_2_9_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.l T4_9.r T5_9.l suffix4895 = some suffix5064 := by decide +kernel

private theorem ok_root_2_9_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.l T4_9.r T5_9.r suffix5064 = some suffix5065 := by decide +kernel

private theorem ok_root_2_9_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.r T4_9.l T5_9.l suffix5065 = some suffix5068 := by decide +kernel

private theorem ok_root_2_9_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.r T4_9.l T5_9.r suffix5068 = some suffix5068 := by decide +kernel

private theorem ok_root_2_9_9_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_9.r.l T5_9.l.l suffix5069 = some suffix5071 := by decide +kernel

private theorem ok_root_2_9_9_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_9.r.l T5_9.l.r suffix5071 = some suffix5071 := by decide +kernel

private theorem ok_root_2_9_9_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_9.r.r T5_9.l.l suffix5071 = some suffix5086 := by decide +kernel

private theorem ok_root_2_9_9_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_9.r.r T5_9.l.r suffix5086 = some suffix5087 := by decide +kernel

private theorem ok_root_2_9_9_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_9.r.l T5_9.l.l suffix5087 = some suffix5088 := by decide +kernel

private theorem ok_root_2_9_9_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_9.r.l T5_9.l.r suffix5088 = some suffix5088 := by decide +kernel

private theorem ok_root_2_9_9_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_9.r.r T5_9.l.l suffix5088 = some suffix5093 := by decide +kernel

private theorem ok_root_2_9_9_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_9.r.r T5_9.l.r suffix5093 = some suffix5094 := by decide +kernel

private theorem ok_root_2_9_9_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_9.r.l T5_9.l.l suffix5094 = some suffix5111 := by decide +kernel

private theorem ok_root_2_9_9_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_9.r.l T5_9.l.r suffix5111 = some suffix5112 := by decide +kernel

private theorem ok_root_2_9_9_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_9.r.r T5_9.l.l suffix5112 = some suffix5145 := by decide +kernel

private theorem ok_root_2_9_9_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_9.r.r T5_9.l.r suffix5145 = some suffix5162 := by decide +kernel

private theorem ok_root_2_9_9_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_9.r.l T5_9.l.l suffix5162 = some suffix5168 := by decide +kernel

private theorem ok_root_2_9_9_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_9.r.l T5_9.l.r suffix5168 = some suffix5169 := by decide +kernel

private theorem ok_root_2_9_9_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_9.r.r T5_9.l.l suffix5169 = some suffix5196 := by decide +kernel

private theorem ok_root_2_9_9_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_9.r.r T5_9.l.r suffix5196 = some suffix5197 := by decide +kernel

private theorem ok_root_2_9_9_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_9.r.l T5_9.l.l suffix5197 = some suffix5198 := by decide +kernel

private theorem ok_root_2_9_9_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_9.r.l T5_9.l.r suffix5198 = some suffix5198 := by decide +kernel

private theorem ok_root_2_9_9_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_9.r.r T5_9.l.l suffix5198 = some suffix5223 := by decide +kernel

private theorem ok_root_2_9_9_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_9.r.r T5_9.l.r suffix5223 = some suffix5224 := by decide +kernel

private theorem ok_root_2_9_9_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_9.r.l T5_9.l.l suffix5224 = some suffix5225 := by decide +kernel

private theorem ok_root_2_9_9_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_9.r.l T5_9.l.r suffix5225 = some suffix5225 := by decide +kernel

private theorem ok_root_2_9_9_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_9.r.r T5_9.l.l suffix5225 = some suffix5241 := by decide +kernel

private theorem ok_root_2_9_9_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_9.r.r T5_9.l.r suffix5241 = some suffix5242 := by decide +kernel

private theorem ok_root_2_9_9_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_9.r.l T5_9.l.l suffix5242 = some suffix5267 := by decide +kernel

private theorem ok_root_2_9_9_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_9.r.l T5_9.l.r suffix5267 = some suffix5268 := by decide +kernel

private theorem ok_root_2_9_9_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_9.r.r T5_9.l.l suffix5268 = some suffix5301 := by decide +kernel

private theorem ok_root_2_9_9_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_9.r.r T5_9.l.r suffix5301 = some suffix5328 := by decide +kernel

private theorem ok_root_2_9_9_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_9.r.l T5_9.l.l suffix5328 = some suffix5342 := by decide +kernel

private theorem ok_root_2_9_9_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_9.r.l T5_9.l.r suffix5342 = some suffix5343 := by decide +kernel

private theorem ok_root_2_9_9_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_9.r.r T5_9.l.l suffix5343 = some suffix5376 := by decide +kernel

private theorem ok_root_2_9_9_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_9.r.r T5_9.l.r suffix5376 = some suffix5396 := by decide +kernel

private theorem ok_root_2_9_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.r T4_9.r T5_9.l suffix5068 = some suffix5396 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_1.l T3_2.r T4_9.r T5_9.l suffix5069 = some suffix5396
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5197)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5087)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5071)
            · exact ok_root_2_9_9_b6_b0
            · exact ok_root_2_9_9_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5086)
            · exact ok_root_2_9_9_b6_b2
            · exact ok_root_2_9_9_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5088)
            · exact ok_root_2_9_9_b6_b4
            · exact ok_root_2_9_9_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5093)
            · exact ok_root_2_9_9_b6_b6
            · exact ok_root_2_9_9_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5162)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5111)
            · exact ok_root_2_9_9_b6_b8
            · exact ok_root_2_9_9_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5145)
            · exact ok_root_2_9_9_b6_b10
            · exact ok_root_2_9_9_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5168)
            · exact ok_root_2_9_9_b6_b12
            · exact ok_root_2_9_9_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5196)
            · exact ok_root_2_9_9_b6_b14
            · exact ok_root_2_9_9_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5242)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
            · exact ok_root_2_9_9_b6_b16
            · exact ok_root_2_9_9_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5223)
            · exact ok_root_2_9_9_b6_b18
            · exact ok_root_2_9_9_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5225)
            · exact ok_root_2_9_9_b6_b20
            · exact ok_root_2_9_9_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5241)
            · exact ok_root_2_9_9_b6_b22
            · exact ok_root_2_9_9_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5328)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5267)
            · exact ok_root_2_9_9_b6_b24
            · exact ok_root_2_9_9_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
            · exact ok_root_2_9_9_b6_b26
            · exact ok_root_2_9_9_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5342)
            · exact ok_root_2_9_9_b6_b28
            · exact ok_root_2_9_9_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5376)
            · exact ok_root_2_9_9_b6_b30
            · exact ok_root_2_9_9_b6_b31

private theorem ok_root_2_9_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.r T4_9.r T5_9.r suffix5396 = some suffix5401 := by decide +kernel

private theorem ok_root_2_9_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_2.l T4_9.l T5_9.l suffix5401 = some suffix5402 := by decide +kernel

private theorem ok_root_2_9_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_2.l T4_9.l T5_9.r suffix5402 = some suffix5402 := by decide +kernel

private theorem ok_root_2_9_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_2.l T4_9.r T5_9.l suffix5402 = some suffix5564 := by decide +kernel

private theorem ok_root_2_9_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_2.l T4_9.r T5_9.r suffix5564 = some suffix5569 := by decide +kernel

private theorem ok_root_2_9_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_2.r T4_9.l T5_9.l suffix5569 = some suffix5570 := by decide +kernel

private theorem ok_root_2_9_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_2.r T4_9.l T5_9.r suffix5570 = some suffix5571 := by decide +kernel

private theorem ok_root_2_9_9_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_9.r.l T5_9.l.l suffix5572 = some suffix5597 := by decide +kernel

private theorem ok_root_2_9_9_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_9.r.l T5_9.l.r suffix5597 = some suffix5598 := by decide +kernel

private theorem ok_root_2_9_9_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_9.r.r T5_9.l.l suffix5598 = some suffix5631 := by decide +kernel

private theorem ok_root_2_9_9_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_9.r.r T5_9.l.r suffix5631 = some suffix5664 := by decide +kernel

private theorem ok_root_2_9_9_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_9.r.l T5_9.l.l suffix5664 = some suffix5665 := by decide +kernel

private theorem ok_root_2_9_9_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_9.r.l T5_9.l.r suffix5665 = some suffix5666 := by decide +kernel

private theorem ok_root_2_9_9_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_9.r.r T5_9.l.l suffix5666 = some suffix5697 := by decide +kernel

private theorem ok_root_2_9_9_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_9.r.r T5_9.l.r suffix5697 = some suffix5726 := by decide +kernel

private theorem ok_root_2_9_9_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_9.r.l T5_9.l.l suffix5726 = some suffix5727 := by decide +kernel

private theorem ok_root_2_9_9_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_9.r.l T5_9.l.r suffix5727 = some suffix5728 := by decide +kernel

private theorem ok_root_2_9_9_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_9.r.r T5_9.l.l suffix5728 = some suffix5729 := by decide +kernel

private theorem ok_root_2_9_9_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_9.r.r T5_9.l.r suffix5729 = some suffix5730 := by decide +kernel

private theorem ok_root_2_9_9_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.r T4_9.r.l T5_9.l.l suffix5730 = some suffix5731 := by decide +kernel

private theorem ok_root_2_9_9_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.r T4_9.r.l T5_9.l.r suffix5731 = some suffix5732 := by decide +kernel

private theorem ok_root_2_9_9_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.r T4_9.r.r T5_9.l.l suffix5732 = some suffix5733 := by decide +kernel

private theorem ok_root_2_9_9_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.r T4_9.r.r T5_9.l.r suffix5733 = some suffix5734 := by decide +kernel

private theorem ok_root_2_9_9_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.l T3_2.r.l T4_9.r.l T5_9.l.l suffix5734 = some suffix5765 := by decide +kernel

private theorem ok_root_2_9_9_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.l T3_2.r.l T4_9.r.l T5_9.l.r suffix5765 = some suffix5766 := by decide +kernel

private theorem ok_root_2_9_9_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.l T3_2.r.l T4_9.r.r T5_9.l.l suffix5766 = some suffix5799 := by decide +kernel

private theorem ok_root_2_9_9_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.l T3_2.r.l T4_9.r.r T5_9.l.r suffix5799 = some suffix5832 := by decide +kernel

private theorem ok_root_2_9_9_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.l T3_2.r.r T4_9.r.l T5_9.l.l suffix5832 = some suffix5833 := by decide +kernel

private theorem ok_root_2_9_9_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.l T3_2.r.r T4_9.r.l T5_9.l.r suffix5833 = some suffix5834 := by decide +kernel

private theorem ok_root_2_9_9_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.l T3_2.r.r T4_9.r.r T5_9.l.l suffix5834 = some suffix5867 := by decide +kernel

private theorem ok_root_2_9_9_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.l T3_2.r.r T4_9.r.r T5_9.l.r suffix5867 = some suffix5900 := by decide +kernel

private theorem ok_root_2_9_9_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.r T3_2.r.l T4_9.r.l T5_9.l.l suffix5900 = some suffix5901 := by decide +kernel

private theorem ok_root_2_9_9_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.r T3_2.r.l T4_9.r.l T5_9.l.r suffix5901 = some suffix5902 := by decide +kernel

private theorem ok_root_2_9_9_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.r T3_2.r.l T4_9.r.r T5_9.l.l suffix5902 = some suffix5935 := by decide +kernel

private theorem ok_root_2_9_9_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.r T3_2.r.l T4_9.r.r T5_9.l.r suffix5935 = some suffix5968 := by decide +kernel

private theorem ok_root_2_9_9_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.r T3_2.r.r T4_9.r.l T5_9.l.l suffix5968 = some suffix5969 := by decide +kernel

private theorem ok_root_2_9_9_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.r T3_2.r.r T4_9.r.l T5_9.l.r suffix5969 = some suffix5970 := by decide +kernel

private theorem ok_root_2_9_9_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.r T3_2.r.r T4_9.r.r T5_9.l.l suffix5970 = some suffix6001 := by decide +kernel

private theorem ok_root_2_9_9_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.r T3_2.r.r T4_9.r.r T5_9.l.r suffix6001 = some suffix6034 := by decide +kernel

private theorem ok_root_2_9_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_2.r T4_9.r T5_9.l suffix5571 = some suffix6034 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_1.r T3_2.r T4_9.r T5_9.l suffix5572 = some suffix6034
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5734)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5726)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5664)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5597)
            · exact ok_root_2_9_9_b14_b0
            · exact ok_root_2_9_9_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5631)
            · exact ok_root_2_9_9_b14_b2
            · exact ok_root_2_9_9_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5665)
            · exact ok_root_2_9_9_b14_b4
            · exact ok_root_2_9_9_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5697)
            · exact ok_root_2_9_9_b14_b6
            · exact ok_root_2_9_9_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5730)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5727)
            · exact ok_root_2_9_9_b14_b8
            · exact ok_root_2_9_9_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5729)
            · exact ok_root_2_9_9_b14_b10
            · exact ok_root_2_9_9_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5731)
            · exact ok_root_2_9_9_b14_b12
            · exact ok_root_2_9_9_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5733)
            · exact ok_root_2_9_9_b14_b14
            · exact ok_root_2_9_9_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5900)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5766)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5765)
            · exact ok_root_2_9_9_b14_b16
            · exact ok_root_2_9_9_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5799)
            · exact ok_root_2_9_9_b14_b18
            · exact ok_root_2_9_9_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5833)
            · exact ok_root_2_9_9_b14_b20
            · exact ok_root_2_9_9_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5867)
            · exact ok_root_2_9_9_b14_b22
            · exact ok_root_2_9_9_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5968)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5901)
            · exact ok_root_2_9_9_b14_b24
            · exact ok_root_2_9_9_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5935)
            · exact ok_root_2_9_9_b14_b26
            · exact ok_root_2_9_9_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5969)
            · exact ok_root_2_9_9_b14_b28
            · exact ok_root_2_9_9_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6001)
            · exact ok_root_2_9_9_b14_b30
            · exact ok_root_2_9_9_b14_b31

private theorem ok_root_2_9_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_2.r T4_9.r T5_9.r suffix6034 = some suffix6072 := by decide +kernel

private theorem ok_root_2_9_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_2.l T4_9.l T5_9.l suffix6072 = some suffix6072 := by decide +kernel

private theorem ok_root_2_9_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_2.l T4_9.l T5_9.r suffix6072 = some suffix6072 := by decide +kernel

private theorem ok_root_2_9_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_2.l T4_9.r T5_9.l suffix6072 = some suffix6106 := by decide +kernel

private theorem ok_root_2_9_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_2.l T4_9.r T5_9.r suffix6106 = some suffix6106 := by decide +kernel

private theorem ok_root_2_9_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_2.r T4_9.l T5_9.l suffix6106 = some suffix6106 := by decide +kernel

private theorem ok_root_2_9_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_2.r T4_9.l T5_9.r suffix6106 = some suffix6106 := by decide +kernel

private theorem ok_root_2_9_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_2.r T4_9.r T5_9.l suffix6106 = some suffix6260 := by decide +kernel

private theorem ok_root_2_9_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_2.r T4_9.r T5_9.r suffix6260 = some suffix6261 := by decide +kernel

private theorem ok_root_2_9_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.l T4_9.l T5_9.l suffix6261 = some suffix6262 := by decide +kernel

private theorem ok_root_2_9_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.l T4_9.l T5_9.r suffix6262 = some suffix6262 := by decide +kernel

private theorem ok_root_2_9_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.l T4_9.r T5_9.l suffix6262 = some suffix6333 := by decide +kernel

private theorem ok_root_2_9_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.l T4_9.r T5_9.r suffix6333 = some suffix6335 := by decide +kernel

private theorem ok_root_2_9_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.r T4_9.l T5_9.l suffix6335 = some suffix6336 := by decide +kernel

private theorem ok_root_2_9_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.r T4_9.l T5_9.r suffix6336 = some suffix6336 := by decide +kernel

private theorem ok_root_2_9_9_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_9.r.l T5_9.l.l suffix6337 = some suffix6338 := by decide +kernel

private theorem ok_root_2_9_9_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_9.r.l T5_9.l.r suffix6338 = some suffix6339 := by decide +kernel

private theorem ok_root_2_9_9_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_9.r.r T5_9.l.l suffix6339 = some suffix6372 := by decide +kernel

private theorem ok_root_2_9_9_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_9.r.r T5_9.l.r suffix6372 = some suffix6403 := by decide +kernel

private theorem ok_root_2_9_9_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_9.r.l T5_9.l.l suffix6403 = some suffix6404 := by decide +kernel

private theorem ok_root_2_9_9_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_9.r.l T5_9.l.r suffix6404 = some suffix6405 := by decide +kernel

private theorem ok_root_2_9_9_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_9.r.r T5_9.l.l suffix6405 = some suffix6438 := by decide +kernel

private theorem ok_root_2_9_9_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_9.r.r T5_9.l.r suffix6438 = some suffix6471 := by decide +kernel

private theorem ok_root_2_9_9_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_9.r.l T5_9.l.l suffix6471 = some suffix6472 := by decide +kernel

private theorem ok_root_2_9_9_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_9.r.l T5_9.l.r suffix6472 = some suffix6473 := by decide +kernel

private theorem ok_root_2_9_9_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_9.r.r T5_9.l.l suffix6473 = some suffix6504 := by decide +kernel

private theorem ok_root_2_9_9_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_9.r.r T5_9.l.r suffix6504 = some suffix6529 := by decide +kernel

private theorem ok_root_2_9_9_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_9.r.l T5_9.l.l suffix6529 = some suffix6530 := by decide +kernel

private theorem ok_root_2_9_9_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_9.r.l T5_9.l.r suffix6530 = some suffix6531 := by decide +kernel

private theorem ok_root_2_9_9_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_9.r.r T5_9.l.l suffix6531 = some suffix6564 := by decide +kernel

private theorem ok_root_2_9_9_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_9.r.r T5_9.l.r suffix6564 = some suffix6597 := by decide +kernel

private theorem ok_root_2_9_9_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_9.r.l T5_9.l.l suffix6597 = some suffix6598 := by decide +kernel

private theorem ok_root_2_9_9_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_9.r.l T5_9.l.r suffix6598 = some suffix6598 := by decide +kernel

private theorem ok_root_2_9_9_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_9.r.r T5_9.l.l suffix6598 = some suffix6599 := by decide +kernel

private theorem ok_root_2_9_9_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_9.r.r T5_9.l.r suffix6599 = some suffix6600 := by decide +kernel

private theorem ok_root_2_9_9_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_9.r.l T5_9.l.l suffix6600 = some suffix6601 := by decide +kernel

private theorem ok_root_2_9_9_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_9.r.l T5_9.l.r suffix6601 = some suffix6601 := by decide +kernel

private theorem ok_root_2_9_9_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_9.r.r T5_9.l.l suffix6601 = some suffix6602 := by decide +kernel

private theorem ok_root_2_9_9_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_9.r.r T5_9.l.r suffix6602 = some suffix6603 := by decide +kernel

private theorem ok_root_2_9_9_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_9.r.l T5_9.l.l suffix6603 = some suffix6603 := by decide +kernel

private theorem ok_root_2_9_9_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_9.r.l T5_9.l.r suffix6603 = some suffix6603 := by decide +kernel

private theorem ok_root_2_9_9_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_9.r.r T5_9.l.l suffix6603 = some suffix6604 := by decide +kernel

private theorem ok_root_2_9_9_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_9.r.r T5_9.l.r suffix6604 = some suffix6605 := by decide +kernel

private theorem ok_root_2_9_9_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_9.r.l T5_9.l.l suffix6605 = some suffix6605 := by decide +kernel

private theorem ok_root_2_9_9_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_9.r.l T5_9.l.r suffix6605 = some suffix6605 := by decide +kernel

private theorem ok_root_2_9_9_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_9.r.r T5_9.l.l suffix6605 = some suffix6606 := by decide +kernel

private theorem ok_root_2_9_9_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_9.r.r T5_9.l.r suffix6606 = some suffix6607 := by decide +kernel

private theorem ok_root_2_9_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.r T4_9.r T5_9.l suffix6336 = some suffix6607 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_2.r T4_9.r T5_9.l suffix6337 = some suffix6607
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6597)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6471)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6403)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6338)
            · exact ok_root_2_9_9_b30_b0
            · exact ok_root_2_9_9_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6372)
            · exact ok_root_2_9_9_b30_b2
            · exact ok_root_2_9_9_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6404)
            · exact ok_root_2_9_9_b30_b4
            · exact ok_root_2_9_9_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6438)
            · exact ok_root_2_9_9_b30_b6
            · exact ok_root_2_9_9_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6529)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6472)
            · exact ok_root_2_9_9_b30_b8
            · exact ok_root_2_9_9_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6504)
            · exact ok_root_2_9_9_b30_b10
            · exact ok_root_2_9_9_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6530)
            · exact ok_root_2_9_9_b30_b12
            · exact ok_root_2_9_9_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6564)
            · exact ok_root_2_9_9_b30_b14
            · exact ok_root_2_9_9_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6603)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6600)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6598)
            · exact ok_root_2_9_9_b30_b16
            · exact ok_root_2_9_9_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6599)
            · exact ok_root_2_9_9_b30_b18
            · exact ok_root_2_9_9_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6601)
            · exact ok_root_2_9_9_b30_b20
            · exact ok_root_2_9_9_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6602)
            · exact ok_root_2_9_9_b30_b22
            · exact ok_root_2_9_9_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6603)
            · exact ok_root_2_9_9_b30_b24
            · exact ok_root_2_9_9_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6604)
            · exact ok_root_2_9_9_b30_b26
            · exact ok_root_2_9_9_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6605)
            · exact ok_root_2_9_9_b30_b28
            · exact ok_root_2_9_9_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6606)
            · exact ok_root_2_9_9_b30_b30
            · exact ok_root_2_9_9_b30_b31

private theorem ok_root_2_9_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.r T4_9.r T5_9.r suffix6607 = some suffix6619 := by decide +kernel

private theorem ok_root_2_9_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_2.v).add T4_9.v).add T5_9.v) T1_8 T2_1 T3_2 T4_9 T5_9 suffix4890 = some suffix6619 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_2 T4_9 T5_9 suffix4891 = some suffix6619
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
            · exact ok_root_2_9_9_b0
            · exact ok_root_2_9_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
            · exact ok_root_2_9_9_b2
            · exact ok_root_2_9_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5068)
            · exact ok_root_2_9_9_b4
            · exact ok_root_2_9_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
            · exact ok_root_2_9_9_b6
            · exact ok_root_2_9_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5569)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5402)
            · exact ok_root_2_9_9_b8
            · exact ok_root_2_9_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5564)
            · exact ok_root_2_9_9_b10
            · exact ok_root_2_9_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_2_9_9_b12
            · exact ok_root_2_9_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6034)
            · exact ok_root_2_9_9_b14
            · exact ok_root_2_9_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6261)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6106)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
            · exact ok_root_2_9_9_b16
            · exact ok_root_2_9_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6106)
            · exact ok_root_2_9_9_b18
            · exact ok_root_2_9_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6106)
            · exact ok_root_2_9_9_b20
            · exact ok_root_2_9_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6260)
            · exact ok_root_2_9_9_b22
            · exact ok_root_2_9_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6262)
            · exact ok_root_2_9_9_b24
            · exact ok_root_2_9_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6333)
            · exact ok_root_2_9_9_b26
            · exact ok_root_2_9_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6336)
            · exact ok_root_2_9_9_b28
            · exact ok_root_2_9_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6607)
            · exact ok_root_2_9_9_b30
            · exact ok_root_2_9_9_b31

private theorem ok_root_2_9_10 : run_root_2_9 T5_10 suffix6619 = some suffix6621 := by decide +kernel

private theorem ok_root_2_9_11 : run_root_2_9 T5_11 suffix6621 = some suffix6621 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix3051 = some suffix6621 := by
  have h12 : allH [] run_root_2_9 suffix6621 = some suffix6621 := rfl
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

private noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_2.v).add T4_10.v).add v.v) T1_8 T2_1 T3_2 T4_10 v

private theorem ok_root_2_10_0 : run_root_2_10 T5_0 suffix6621 = some suffix6621 := by decide +kernel

private theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix6621 = some suffix6621 := by decide +kernel

private theorem ok_root_2_10_2 : run_root_2_10 T5_2 suffix6621 = some suffix6621 := by decide +kernel

private theorem ok_root_2_10_3 : run_root_2_10 T5_3 suffix6621 = some suffix6621 := by decide +kernel

private theorem ok_root_2_10_4 : run_root_2_10 T5_4 suffix6621 = some suffix6621 := by decide +kernel

private theorem ok_root_2_10_5 : run_root_2_10 T5_5 suffix6621 = some suffix6621 := by decide +kernel

private theorem ok_root_2_10_6 : run_root_2_10 T5_6 suffix6621 = some suffix6621 := by decide +kernel

private theorem ok_root_2_10_7 : run_root_2_10 T5_7 suffix6621 = some suffix6622 := by decide +kernel

private theorem ok_root_2_10_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.l T4_10.l T5_8.l suffix6623 = some suffix6632 := by decide +kernel

private theorem ok_root_2_10_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.l T4_10.l T5_8.r suffix6632 = some suffix6833 := by decide +kernel

private theorem ok_root_2_10_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.l T4_10.r T5_8.l suffix6833 = some suffix6834 := by decide +kernel

private theorem ok_root_2_10_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.l T4_10.r T5_8.r suffix6834 = some suffix6835 := by decide +kernel

private theorem ok_root_2_10_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.r T4_10.l T5_8.l suffix6835 = some suffix6840 := by decide +kernel

private theorem ok_root_2_10_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.l suffix6841 = some suffix6842 := by decide +kernel

private theorem ok_root_2_10_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.r suffix6842 = some suffix6864 := by decide +kernel

private theorem ok_root_2_10_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.l suffix6864 = some suffix6865 := by decide +kernel

private theorem ok_root_2_10_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.r suffix6865 = some suffix6866 := by decide +kernel

private theorem ok_root_2_10_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.l suffix6866 = some suffix6867 := by decide +kernel

private theorem ok_root_2_10_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.r suffix6867 = some suffix6873 := by decide +kernel

private theorem ok_root_2_10_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.l suffix6873 = some suffix6873 := by decide +kernel

private theorem ok_root_2_10_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.r suffix6873 = some suffix6874 := by decide +kernel

private theorem ok_root_2_10_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.l suffix6874 = some suffix6875 := by decide +kernel

private theorem ok_root_2_10_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.r suffix6875 = some suffix6908 := by decide +kernel

private theorem ok_root_2_10_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.l suffix6908 = some suffix6909 := by decide +kernel

private theorem ok_root_2_10_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.r suffix6909 = some suffix6910 := by decide +kernel

private theorem ok_root_2_10_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.l suffix6910 = some suffix6911 := by decide +kernel

private theorem ok_root_2_10_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.r suffix6911 = some suffix6933 := by decide +kernel

private theorem ok_root_2_10_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.l suffix6933 = some suffix6933 := by decide +kernel

private theorem ok_root_2_10_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.r suffix6933 = some suffix6934 := by decide +kernel

private theorem ok_root_2_10_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.l suffix6934 = some suffix6966 := by decide +kernel

private theorem ok_root_2_10_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.r suffix6966 = some suffix6999 := by decide +kernel

private theorem ok_root_2_10_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.l suffix6999 = some suffix7000 := by decide +kernel

private theorem ok_root_2_10_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.r suffix7000 = some suffix7029 := by decide +kernel

private theorem ok_root_2_10_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.l suffix7029 = some suffix7040 := by decide +kernel

private theorem ok_root_2_10_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.r suffix7040 = some suffix7069 := by decide +kernel

private theorem ok_root_2_10_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.l suffix7069 = some suffix7070 := by decide +kernel

private theorem ok_root_2_10_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.r suffix7070 = some suffix7086 := by decide +kernel

private theorem ok_root_2_10_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.l suffix7086 = some suffix7118 := by decide +kernel

private theorem ok_root_2_10_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.r suffix7118 = some suffix7151 := by decide +kernel

private theorem ok_root_2_10_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.l suffix7151 = some suffix7152 := by decide +kernel

private theorem ok_root_2_10_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.r suffix7152 = some suffix7185 := by decide +kernel

private theorem ok_root_2_10_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.l suffix7185 = some suffix7203 := by decide +kernel

private theorem ok_root_2_10_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.r suffix7203 = some suffix7236 := by decide +kernel

private theorem ok_root_2_10_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.l suffix7236 = some suffix7237 := by decide +kernel

private theorem ok_root_2_10_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.r suffix7237 = some suffix7264 := by decide +kernel

private theorem ok_root_2_10_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.r T4_10.l T5_8.r suffix6840 = some suffix7264 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_1.l T3_2.r T4_10.l T5_8.r suffix6841 = some suffix7264
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6934)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6874)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6842)
            · exact ok_root_2_10_8_b5_b0
            · exact ok_root_2_10_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6865)
            · exact ok_root_2_10_8_b5_b2
            · exact ok_root_2_10_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6867)
            · exact ok_root_2_10_8_b5_b4
            · exact ok_root_2_10_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6873)
            · exact ok_root_2_10_8_b5_b6
            · exact ok_root_2_10_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6910)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6875)
            · exact ok_root_2_10_8_b5_b8
            · exact ok_root_2_10_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6909)
            · exact ok_root_2_10_8_b5_b10
            · exact ok_root_2_10_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6911)
            · exact ok_root_2_10_8_b5_b12
            · exact ok_root_2_10_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6933)
            · exact ok_root_2_10_8_b5_b14
            · exact ok_root_2_10_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7086)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6966)
            · exact ok_root_2_10_8_b5_b16
            · exact ok_root_2_10_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7000)
            · exact ok_root_2_10_8_b5_b18
            · exact ok_root_2_10_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7040)
            · exact ok_root_2_10_8_b5_b20
            · exact ok_root_2_10_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7070)
            · exact ok_root_2_10_8_b5_b22
            · exact ok_root_2_10_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7118)
            · exact ok_root_2_10_8_b5_b24
            · exact ok_root_2_10_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7152)
            · exact ok_root_2_10_8_b5_b26
            · exact ok_root_2_10_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
            · exact ok_root_2_10_8_b5_b28
            · exact ok_root_2_10_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7237)
            · exact ok_root_2_10_8_b5_b30
            · exact ok_root_2_10_8_b5_b31

private theorem ok_root_2_10_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.r T4_10.r T5_8.l suffix7264 = some suffix7264 := by decide +kernel

private theorem ok_root_2_10_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.r T4_10.r T5_8.r suffix7264 = some suffix7271 := by decide +kernel

private theorem ok_root_2_10_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.l T4_10.l T5_8.l suffix7271 = some suffix7272 := by decide +kernel

private theorem ok_root_2_10_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.l T4_10.l T5_8.r suffix7272 = some suffix7321 := by decide +kernel

private theorem ok_root_2_10_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.l T4_10.r T5_8.l suffix7321 = some suffix7321 := by decide +kernel

private theorem ok_root_2_10_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.l T4_10.r T5_8.r suffix7321 = some suffix7322 := by decide +kernel

private theorem ok_root_2_10_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.r T4_10.l T5_8.l suffix7322 = some suffix7323 := by decide +kernel

private theorem ok_root_2_10_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.r T4_10.l T5_8.r suffix7323 = some suffix7484 := by decide +kernel

private theorem ok_root_2_10_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.r T4_10.r T5_8.l suffix7484 = some suffix7484 := by decide +kernel

private theorem ok_root_2_10_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.r T4_10.r T5_8.r suffix7484 = some suffix7487 := by decide +kernel

private theorem ok_root_2_10_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.l T4_10.l T5_8.l suffix7487 = some suffix7488 := by decide +kernel

private theorem ok_root_2_10_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.l T4_10.l T5_8.r suffix7488 = some suffix7653 := by decide +kernel

private theorem ok_root_2_10_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.l T4_10.r T5_8.l suffix7653 = some suffix7654 := by decide +kernel

private theorem ok_root_2_10_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.l T4_10.r T5_8.r suffix7654 = some suffix7655 := by decide +kernel

private theorem ok_root_2_10_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.r T4_10.l T5_8.l suffix7655 = some suffix7656 := by decide +kernel

private theorem ok_root_2_10_8_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.l suffix7657 = some suffix7685 := by decide +kernel

private theorem ok_root_2_10_8_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.r suffix7685 = some suffix7718 := by decide +kernel

private theorem ok_root_2_10_8_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.l suffix7718 = some suffix7719 := by decide +kernel

private theorem ok_root_2_10_8_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.r suffix7719 = some suffix7752 := by decide +kernel

private theorem ok_root_2_10_8_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.l suffix7752 = some suffix7764 := by decide +kernel

private theorem ok_root_2_10_8_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.r suffix7764 = some suffix7793 := by decide +kernel

private theorem ok_root_2_10_8_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.l suffix7793 = some suffix7794 := by decide +kernel

private theorem ok_root_2_10_8_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.r suffix7794 = some suffix7825 := by decide +kernel

private theorem ok_root_2_10_8_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.l suffix7825 = some suffix7858 := by decide +kernel

private theorem ok_root_2_10_8_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.r suffix7858 = some suffix7891 := by decide +kernel

private theorem ok_root_2_10_8_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.l suffix7891 = some suffix7892 := by decide +kernel

private theorem ok_root_2_10_8_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.r suffix7892 = some suffix7925 := by decide +kernel

private theorem ok_root_2_10_8_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.l suffix7925 = some suffix7926 := by decide +kernel

private theorem ok_root_2_10_8_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.r suffix7926 = some suffix7959 := by decide +kernel

private theorem ok_root_2_10_8_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.l suffix7959 = some suffix7960 := by decide +kernel

private theorem ok_root_2_10_8_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.r suffix7960 = some suffix7993 := by decide +kernel

private theorem ok_root_2_10_8_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.l suffix7993 = some suffix7994 := by decide +kernel

private theorem ok_root_2_10_8_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.r suffix7994 = some suffix7995 := by decide +kernel

private theorem ok_root_2_10_8_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.l suffix7995 = some suffix7996 := by decide +kernel

private theorem ok_root_2_10_8_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.r suffix7996 = some suffix7997 := by decide +kernel

private theorem ok_root_2_10_8_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.l suffix7997 = some suffix7998 := by decide +kernel

private theorem ok_root_2_10_8_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.r suffix7998 = some suffix7999 := by decide +kernel

private theorem ok_root_2_10_8_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.l suffix7999 = some suffix8000 := by decide +kernel

private theorem ok_root_2_10_8_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.r suffix8000 = some suffix8001 := by decide +kernel

private theorem ok_root_2_10_8_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.l suffix8001 = some suffix8002 := by decide +kernel

private theorem ok_root_2_10_8_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.r suffix8002 = some suffix8035 := by decide +kernel

private theorem ok_root_2_10_8_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.l suffix8035 = some suffix8036 := by decide +kernel

private theorem ok_root_2_10_8_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.r suffix8036 = some suffix8069 := by decide +kernel

private theorem ok_root_2_10_8_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.l suffix8069 = some suffix8070 := by decide +kernel

private theorem ok_root_2_10_8_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.r suffix8070 = some suffix8099 := by decide +kernel

private theorem ok_root_2_10_8_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.l suffix8099 = some suffix8100 := by decide +kernel

private theorem ok_root_2_10_8_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.r suffix8100 = some suffix8133 := by decide +kernel

private theorem ok_root_2_10_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.r T4_10.l T5_8.r suffix7656 = some suffix8133 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.l T3_2.r T4_10.l T5_8.r suffix7657 = some suffix8133
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7993)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7825)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7752)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7685)
            · exact ok_root_2_10_8_b21_b0
            · exact ok_root_2_10_8_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7719)
            · exact ok_root_2_10_8_b21_b2
            · exact ok_root_2_10_8_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7764)
            · exact ok_root_2_10_8_b21_b4
            · exact ok_root_2_10_8_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7794)
            · exact ok_root_2_10_8_b21_b6
            · exact ok_root_2_10_8_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7858)
            · exact ok_root_2_10_8_b21_b8
            · exact ok_root_2_10_8_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7892)
            · exact ok_root_2_10_8_b21_b10
            · exact ok_root_2_10_8_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7926)
            · exact ok_root_2_10_8_b21_b12
            · exact ok_root_2_10_8_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7960)
            · exact ok_root_2_10_8_b21_b14
            · exact ok_root_2_10_8_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8001)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7994)
            · exact ok_root_2_10_8_b21_b16
            · exact ok_root_2_10_8_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
            · exact ok_root_2_10_8_b21_b18
            · exact ok_root_2_10_8_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7998)
            · exact ok_root_2_10_8_b21_b20
            · exact ok_root_2_10_8_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8000)
            · exact ok_root_2_10_8_b21_b22
            · exact ok_root_2_10_8_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8002)
            · exact ok_root_2_10_8_b21_b24
            · exact ok_root_2_10_8_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8036)
            · exact ok_root_2_10_8_b21_b26
            · exact ok_root_2_10_8_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8070)
            · exact ok_root_2_10_8_b21_b28
            · exact ok_root_2_10_8_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8100)
            · exact ok_root_2_10_8_b21_b30
            · exact ok_root_2_10_8_b21_b31

private theorem ok_root_2_10_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.r T4_10.r T5_8.l suffix8133 = some suffix8134 := by decide +kernel

private theorem ok_root_2_10_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.r T4_10.r T5_8.r suffix8134 = some suffix8180 := by decide +kernel

private theorem ok_root_2_10_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.l T4_10.l T5_8.l suffix8180 = some suffix8181 := by decide +kernel

private theorem ok_root_2_10_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.l T4_10.l T5_8.r suffix8181 = some suffix8260 := by decide +kernel

private theorem ok_root_2_10_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.l T4_10.r T5_8.l suffix8260 = some suffix8260 := by decide +kernel

private theorem ok_root_2_10_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.l T4_10.r T5_8.r suffix8260 = some suffix8263 := by decide +kernel

private theorem ok_root_2_10_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.r T4_10.l T5_8.l suffix8263 = some suffix8264 := by decide +kernel

private theorem ok_root_2_10_8_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_8.r.l suffix8265 = some suffix8266 := by decide +kernel

private theorem ok_root_2_10_8_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_8.r.r suffix8266 = some suffix8299 := by decide +kernel

private theorem ok_root_2_10_8_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_8.r.l suffix8299 = some suffix8300 := by decide +kernel

private theorem ok_root_2_10_8_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_8.r.r suffix8300 = some suffix8333 := by decide +kernel

private theorem ok_root_2_10_8_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_8.r.l suffix8333 = some suffix8334 := by decide +kernel

private theorem ok_root_2_10_8_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_8.r.r suffix8334 = some suffix8367 := by decide +kernel

private theorem ok_root_2_10_8_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_8.r.l suffix8367 = some suffix8368 := by decide +kernel

private theorem ok_root_2_10_8_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_8.r.r suffix8368 = some suffix8401 := by decide +kernel

private theorem ok_root_2_10_8_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_8.r.l suffix8401 = some suffix8402 := by decide +kernel

private theorem ok_root_2_10_8_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_8.r.r suffix8402 = some suffix8403 := by decide +kernel

private theorem ok_root_2_10_8_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_8.r.l suffix8403 = some suffix8403 := by decide +kernel

private theorem ok_root_2_10_8_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_8.r.r suffix8403 = some suffix8404 := by decide +kernel

private theorem ok_root_2_10_8_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_8.r.l suffix8404 = some suffix8405 := by decide +kernel

private theorem ok_root_2_10_8_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_8.r.r suffix8405 = some suffix8406 := by decide +kernel

private theorem ok_root_2_10_8_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_8.r.l suffix8406 = some suffix8407 := by decide +kernel

private theorem ok_root_2_10_8_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_8.r.r suffix8407 = some suffix8408 := by decide +kernel

private theorem ok_root_2_10_8_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_8.r.l suffix8408 = some suffix8409 := by decide +kernel

private theorem ok_root_2_10_8_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_8.r.r suffix8409 = some suffix8440 := by decide +kernel

private theorem ok_root_2_10_8_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_8.r.l suffix8440 = some suffix8441 := by decide +kernel

private theorem ok_root_2_10_8_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_8.r.r suffix8441 = some suffix8472 := by decide +kernel

private theorem ok_root_2_10_8_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_8.r.l suffix8472 = some suffix8473 := by decide +kernel

private theorem ok_root_2_10_8_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_8.r.r suffix8473 = some suffix8506 := by decide +kernel

private theorem ok_root_2_10_8_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_8.r.l suffix8506 = some suffix8507 := by decide +kernel

private theorem ok_root_2_10_8_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_8.r.r suffix8507 = some suffix8540 := by decide +kernel

private theorem ok_root_2_10_8_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_8.r.l suffix8540 = some suffix8540 := by decide +kernel

private theorem ok_root_2_10_8_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_8.r.r suffix8540 = some suffix8541 := by decide +kernel

private theorem ok_root_2_10_8_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_8.r.l suffix8541 = some suffix8541 := by decide +kernel

private theorem ok_root_2_10_8_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_8.r.r suffix8541 = some suffix8542 := by decide +kernel

private theorem ok_root_2_10_8_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_8.r.l suffix8542 = some suffix8542 := by decide +kernel

private theorem ok_root_2_10_8_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_8.r.r suffix8542 = some suffix8543 := by decide +kernel

private theorem ok_root_2_10_8_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_8.r.l suffix8543 = some suffix8543 := by decide +kernel

private theorem ok_root_2_10_8_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_8.r.r suffix8543 = some suffix8544 := by decide +kernel

private theorem ok_root_2_10_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.r T4_10.l T5_8.r suffix8264 = some suffix8544 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_2.r T4_10.l T5_8.r suffix8265 = some suffix8544
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8408)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8266)
            · exact ok_root_2_10_8_b29_b0
            · exact ok_root_2_10_8_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8300)
            · exact ok_root_2_10_8_b29_b2
            · exact ok_root_2_10_8_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
            · exact ok_root_2_10_8_b29_b4
            · exact ok_root_2_10_8_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
            · exact ok_root_2_10_8_b29_b6
            · exact ok_root_2_10_8_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8402)
            · exact ok_root_2_10_8_b29_b8
            · exact ok_root_2_10_8_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8403)
            · exact ok_root_2_10_8_b29_b10
            · exact ok_root_2_10_8_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8405)
            · exact ok_root_2_10_8_b29_b12
            · exact ok_root_2_10_8_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8407)
            · exact ok_root_2_10_8_b29_b14
            · exact ok_root_2_10_8_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8540)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8472)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8409)
            · exact ok_root_2_10_8_b29_b16
            · exact ok_root_2_10_8_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8441)
            · exact ok_root_2_10_8_b29_b18
            · exact ok_root_2_10_8_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8473)
            · exact ok_root_2_10_8_b29_b20
            · exact ok_root_2_10_8_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8507)
            · exact ok_root_2_10_8_b29_b22
            · exact ok_root_2_10_8_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8542)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8540)
            · exact ok_root_2_10_8_b29_b24
            · exact ok_root_2_10_8_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8541)
            · exact ok_root_2_10_8_b29_b26
            · exact ok_root_2_10_8_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8542)
            · exact ok_root_2_10_8_b29_b28
            · exact ok_root_2_10_8_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8543)
            · exact ok_root_2_10_8_b29_b30
            · exact ok_root_2_10_8_b29_b31

private theorem ok_root_2_10_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.r T4_10.r T5_8.l suffix8544 = some suffix8544 := by decide +kernel

private theorem ok_root_2_10_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.r T4_10.r T5_8.r suffix8544 = some suffix8561 := by decide +kernel

private theorem ok_root_2_10_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_2.v).add T4_10.v).add T5_8.v) T1_8 T2_1 T3_2 T4_10 T5_8 suffix6622 = some suffix8561 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_2 T4_10 T5_8 suffix6623 = some suffix8561
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7487)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7271)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6632)
            · exact ok_root_2_10_8_b0
            · exact ok_root_2_10_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6834)
            · exact ok_root_2_10_8_b2
            · exact ok_root_2_10_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6840)
            · exact ok_root_2_10_8_b4
            · exact ok_root_2_10_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
            · exact ok_root_2_10_8_b6
            · exact ok_root_2_10_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7272)
            · exact ok_root_2_10_8_b8
            · exact ok_root_2_10_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7321)
            · exact ok_root_2_10_8_b10
            · exact ok_root_2_10_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7323)
            · exact ok_root_2_10_8_b12
            · exact ok_root_2_10_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7484)
            · exact ok_root_2_10_8_b14
            · exact ok_root_2_10_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8180)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7488)
            · exact ok_root_2_10_8_b16
            · exact ok_root_2_10_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7654)
            · exact ok_root_2_10_8_b18
            · exact ok_root_2_10_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7656)
            · exact ok_root_2_10_8_b20
            · exact ok_root_2_10_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8134)
            · exact ok_root_2_10_8_b22
            · exact ok_root_2_10_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8181)
            · exact ok_root_2_10_8_b24
            · exact ok_root_2_10_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8260)
            · exact ok_root_2_10_8_b26
            · exact ok_root_2_10_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8264)
            · exact ok_root_2_10_8_b28
            · exact ok_root_2_10_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8544)
            · exact ok_root_2_10_8_b30
            · exact ok_root_2_10_8_b31

private theorem ok_root_2_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.l T4_10.l T5_9.l suffix8562 = some suffix8659 := by decide +kernel

private theorem ok_root_2_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.l T4_10.l T5_9.r suffix8659 = some suffix8660 := by decide +kernel

private theorem ok_root_2_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.l T4_10.r T5_9.l suffix8660 = some suffix8661 := by decide +kernel

private theorem ok_root_2_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.l T4_10.r T5_9.r suffix8661 = some suffix8661 := by decide +kernel

private theorem ok_root_2_10_9_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.l suffix8662 = some suffix8663 := by decide +kernel

private theorem ok_root_2_10_9_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.r suffix8663 = some suffix8664 := by decide +kernel

private theorem ok_root_2_10_9_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.l suffix8664 = some suffix8665 := by decide +kernel

private theorem ok_root_2_10_9_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.r suffix8665 = some suffix8665 := by decide +kernel

private theorem ok_root_2_10_9_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.l suffix8665 = some suffix8666 := by decide +kernel

private theorem ok_root_2_10_9_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.r suffix8666 = some suffix8667 := by decide +kernel

private theorem ok_root_2_10_9_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.l suffix8667 = some suffix8668 := by decide +kernel

private theorem ok_root_2_10_9_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.r suffix8668 = some suffix8668 := by decide +kernel

private theorem ok_root_2_10_9_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.l suffix8668 = some suffix8700 := by decide +kernel

private theorem ok_root_2_10_9_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.r suffix8700 = some suffix8701 := by decide +kernel

private theorem ok_root_2_10_9_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.l suffix8701 = some suffix8702 := by decide +kernel

private theorem ok_root_2_10_9_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.r suffix8702 = some suffix8703 := by decide +kernel

private theorem ok_root_2_10_9_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.l suffix8703 = some suffix8729 := by decide +kernel

private theorem ok_root_2_10_9_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.r suffix8729 = some suffix8730 := by decide +kernel

private theorem ok_root_2_10_9_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.l suffix8730 = some suffix8731 := by decide +kernel

private theorem ok_root_2_10_9_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.r suffix8731 = some suffix8732 := by decide +kernel

private theorem ok_root_2_10_9_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.l suffix8732 = some suffix8759 := by decide +kernel

private theorem ok_root_2_10_9_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.r suffix8759 = some suffix8760 := by decide +kernel

private theorem ok_root_2_10_9_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.l suffix8760 = some suffix8761 := by decide +kernel

private theorem ok_root_2_10_9_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.r suffix8761 = some suffix8762 := by decide +kernel

private theorem ok_root_2_10_9_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.l suffix8762 = some suffix8787 := by decide +kernel

private theorem ok_root_2_10_9_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.r suffix8787 = some suffix8788 := by decide +kernel

private theorem ok_root_2_10_9_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.l suffix8788 = some suffix8789 := by decide +kernel

private theorem ok_root_2_10_9_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.r suffix8789 = some suffix8790 := by decide +kernel

private theorem ok_root_2_10_9_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.l suffix8790 = some suffix8823 := by decide +kernel

private theorem ok_root_2_10_9_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.r suffix8823 = some suffix8854 := by decide +kernel

private theorem ok_root_2_10_9_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.l suffix8854 = some suffix8886 := by decide +kernel

private theorem ok_root_2_10_9_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.r suffix8886 = some suffix8887 := by decide +kernel

private theorem ok_root_2_10_9_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.l suffix8887 = some suffix8920 := by decide +kernel

private theorem ok_root_2_10_9_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.r suffix8920 = some suffix8953 := by decide +kernel

private theorem ok_root_2_10_9_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.l suffix8953 = some suffix8986 := by decide +kernel

private theorem ok_root_2_10_9_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.r suffix8986 = some suffix8987 := by decide +kernel

private theorem ok_root_2_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.r T4_10.l T5_9.l suffix8661 = some suffix8987 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_1.l T3_2.r T4_10.l T5_9.l suffix8662 = some suffix8987
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8732)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8668)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8663)
            · exact ok_root_2_10_9_b4_b0
            · exact ok_root_2_10_9_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8665)
            · exact ok_root_2_10_9_b4_b2
            · exact ok_root_2_10_9_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8666)
            · exact ok_root_2_10_9_b4_b4
            · exact ok_root_2_10_9_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8668)
            · exact ok_root_2_10_9_b4_b6
            · exact ok_root_2_10_9_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8700)
            · exact ok_root_2_10_9_b4_b8
            · exact ok_root_2_10_9_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8702)
            · exact ok_root_2_10_9_b4_b10
            · exact ok_root_2_10_9_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8729)
            · exact ok_root_2_10_9_b4_b12
            · exact ok_root_2_10_9_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8731)
            · exact ok_root_2_10_9_b4_b14
            · exact ok_root_2_10_9_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8790)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8762)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8759)
            · exact ok_root_2_10_9_b4_b16
            · exact ok_root_2_10_9_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8761)
            · exact ok_root_2_10_9_b4_b18
            · exact ok_root_2_10_9_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8787)
            · exact ok_root_2_10_9_b4_b20
            · exact ok_root_2_10_9_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8789)
            · exact ok_root_2_10_9_b4_b22
            · exact ok_root_2_10_9_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8823)
            · exact ok_root_2_10_9_b4_b24
            · exact ok_root_2_10_9_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8886)
            · exact ok_root_2_10_9_b4_b26
            · exact ok_root_2_10_9_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8920)
            · exact ok_root_2_10_9_b4_b28
            · exact ok_root_2_10_9_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8986)
            · exact ok_root_2_10_9_b4_b30
            · exact ok_root_2_10_9_b4_b31

private theorem ok_root_2_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.r T4_10.l T5_9.r suffix8987 = some suffix8994 := by decide +kernel

private theorem ok_root_2_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.r T4_10.r T5_9.l suffix8994 = some suffix9001 := by decide +kernel

private theorem ok_root_2_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.r T4_10.r T5_9.r suffix9001 = some suffix9002 := by decide +kernel

private theorem ok_root_2_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_2.l T4_10.l T5_9.l suffix9002 = some suffix9154 := by decide +kernel

private theorem ok_root_2_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_2.l T4_10.l T5_9.r suffix9154 = some suffix9160 := by decide +kernel

private theorem ok_root_2_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_2.l T4_10.r T5_9.l suffix9160 = some suffix9161 := by decide +kernel

private theorem ok_root_2_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_2.l T4_10.r T5_9.r suffix9161 = some suffix9161 := by decide +kernel

private theorem ok_root_2_10_9_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.l suffix9162 = some suffix9195 := by decide +kernel

private theorem ok_root_2_10_9_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.r suffix9195 = some suffix9225 := by decide +kernel

private theorem ok_root_2_10_9_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.l suffix9225 = some suffix9226 := by decide +kernel

private theorem ok_root_2_10_9_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.r suffix9226 = some suffix9227 := by decide +kernel

private theorem ok_root_2_10_9_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.l suffix9227 = some suffix9259 := by decide +kernel

private theorem ok_root_2_10_9_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.r suffix9259 = some suffix9291 := by decide +kernel

private theorem ok_root_2_10_9_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.l suffix9291 = some suffix9292 := by decide +kernel

private theorem ok_root_2_10_9_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.r suffix9292 = some suffix9293 := by decide +kernel

private theorem ok_root_2_10_9_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.l suffix9293 = some suffix9294 := by decide +kernel

private theorem ok_root_2_10_9_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.r suffix9294 = some suffix9295 := by decide +kernel

private theorem ok_root_2_10_9_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.l suffix9295 = some suffix9296 := by decide +kernel

private theorem ok_root_2_10_9_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.r suffix9296 = some suffix9297 := by decide +kernel

private theorem ok_root_2_10_9_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.l suffix9297 = some suffix9298 := by decide +kernel

private theorem ok_root_2_10_9_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.r suffix9298 = some suffix9299 := by decide +kernel

private theorem ok_root_2_10_9_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.l suffix9299 = some suffix9300 := by decide +kernel

private theorem ok_root_2_10_9_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.r suffix9300 = some suffix9301 := by decide +kernel

private theorem ok_root_2_10_9_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.l suffix9301 = some suffix9334 := by decide +kernel

private theorem ok_root_2_10_9_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.r suffix9334 = some suffix9367 := by decide +kernel

private theorem ok_root_2_10_9_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.l suffix9367 = some suffix9400 := by decide +kernel

private theorem ok_root_2_10_9_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.r suffix9400 = some suffix9431 := by decide +kernel

private theorem ok_root_2_10_9_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.l suffix9431 = some suffix9464 := by decide +kernel

private theorem ok_root_2_10_9_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.r suffix9464 = some suffix9497 := by decide +kernel

private theorem ok_root_2_10_9_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.l suffix9497 = some suffix9530 := by decide +kernel

private theorem ok_root_2_10_9_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.r suffix9530 = some suffix9563 := by decide +kernel

private theorem ok_root_2_10_9_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.l suffix9563 = some suffix9596 := by decide +kernel

private theorem ok_root_2_10_9_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.r suffix9596 = some suffix9629 := by decide +kernel

private theorem ok_root_2_10_9_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.l suffix9629 = some suffix9655 := by decide +kernel

private theorem ok_root_2_10_9_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.r suffix9655 = some suffix9684 := by decide +kernel

private theorem ok_root_2_10_9_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.l suffix9684 = some suffix9717 := by decide +kernel

private theorem ok_root_2_10_9_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.r suffix9717 = some suffix9750 := by decide +kernel

private theorem ok_root_2_10_9_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.l suffix9750 = some suffix9781 := by decide +kernel

private theorem ok_root_2_10_9_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.r suffix9781 = some suffix9814 := by decide +kernel

private theorem ok_root_2_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_2.r T4_10.l T5_9.l suffix9161 = some suffix9814 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_1.r T3_2.r T4_10.l T5_9.l suffix9162 = some suffix9814
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9301)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9293)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9195)
            · exact ok_root_2_10_9_b12_b0
            · exact ok_root_2_10_9_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9226)
            · exact ok_root_2_10_9_b12_b2
            · exact ok_root_2_10_9_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9259)
            · exact ok_root_2_10_9_b12_b4
            · exact ok_root_2_10_9_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9292)
            · exact ok_root_2_10_9_b12_b6
            · exact ok_root_2_10_9_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9294)
            · exact ok_root_2_10_9_b12_b8
            · exact ok_root_2_10_9_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9296)
            · exact ok_root_2_10_9_b12_b10
            · exact ok_root_2_10_9_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9298)
            · exact ok_root_2_10_9_b12_b12
            · exact ok_root_2_10_9_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9300)
            · exact ok_root_2_10_9_b12_b14
            · exact ok_root_2_10_9_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9334)
            · exact ok_root_2_10_9_b12_b16
            · exact ok_root_2_10_9_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9400)
            · exact ok_root_2_10_9_b12_b18
            · exact ok_root_2_10_9_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9464)
            · exact ok_root_2_10_9_b12_b20
            · exact ok_root_2_10_9_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9530)
            · exact ok_root_2_10_9_b12_b22
            · exact ok_root_2_10_9_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9684)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9596)
            · exact ok_root_2_10_9_b12_b24
            · exact ok_root_2_10_9_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9655)
            · exact ok_root_2_10_9_b12_b26
            · exact ok_root_2_10_9_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9750)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9717)
            · exact ok_root_2_10_9_b12_b28
            · exact ok_root_2_10_9_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9781)
            · exact ok_root_2_10_9_b12_b30
            · exact ok_root_2_10_9_b12_b31

private theorem ok_root_2_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_2.r T4_10.l T5_9.r suffix9814 = some suffix9956 := by decide +kernel

private theorem ok_root_2_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_2.r T4_10.r T5_9.l suffix9956 = some suffix9965 := by decide +kernel

private theorem ok_root_2_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_2.r T4_10.r T5_9.r suffix9965 = some suffix9969 := by decide +kernel

private theorem ok_root_2_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_2.l T4_10.l T5_9.l suffix9969 = some suffix10077 := by decide +kernel

private theorem ok_root_2_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_2.l T4_10.l T5_9.r suffix10077 = some suffix10078 := by decide +kernel

private theorem ok_root_2_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_2.l T4_10.r T5_9.l suffix10078 = some suffix10082 := by decide +kernel

private theorem ok_root_2_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_2.l T4_10.r T5_9.r suffix10082 = some suffix10082 := by decide +kernel

private theorem ok_root_2_10_9_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.l suffix10083 = some suffix10111 := by decide +kernel

private theorem ok_root_2_10_9_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.r suffix10111 = some suffix10112 := by decide +kernel

private theorem ok_root_2_10_9_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.l suffix10112 = some suffix10136 := by decide +kernel

private theorem ok_root_2_10_9_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.r suffix10136 = some suffix10137 := by decide +kernel

private theorem ok_root_2_10_9_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.l suffix10137 = some suffix10167 := by decide +kernel

private theorem ok_root_2_10_9_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.r suffix10167 = some suffix10168 := by decide +kernel

private theorem ok_root_2_10_9_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.l suffix10168 = some suffix10169 := by decide +kernel

private theorem ok_root_2_10_9_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.r suffix10169 = some suffix10170 := by decide +kernel

private theorem ok_root_2_10_9_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.l suffix10170 = some suffix10203 := by decide +kernel

private theorem ok_root_2_10_9_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.r suffix10203 = some suffix10234 := by decide +kernel

private theorem ok_root_2_10_9_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.l suffix10234 = some suffix10267 := by decide +kernel

private theorem ok_root_2_10_9_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.r suffix10267 = some suffix10296 := by decide +kernel

private theorem ok_root_2_10_9_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.l suffix10296 = some suffix10329 := by decide +kernel

private theorem ok_root_2_10_9_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.r suffix10329 = some suffix10362 := by decide +kernel

private theorem ok_root_2_10_9_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.l suffix10362 = some suffix10395 := by decide +kernel

private theorem ok_root_2_10_9_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.r suffix10395 = some suffix10428 := by decide +kernel

private theorem ok_root_2_10_9_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.l suffix10428 = some suffix10429 := by decide +kernel

private theorem ok_root_2_10_9_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.r suffix10429 = some suffix10430 := by decide +kernel

private theorem ok_root_2_10_9_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.l suffix10430 = some suffix10431 := by decide +kernel

private theorem ok_root_2_10_9_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.r suffix10431 = some suffix10432 := by decide +kernel

private theorem ok_root_2_10_9_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.l suffix10432 = some suffix10433 := by decide +kernel

private theorem ok_root_2_10_9_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.r suffix10433 = some suffix10434 := by decide +kernel

private theorem ok_root_2_10_9_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.l suffix10434 = some suffix10435 := by decide +kernel

private theorem ok_root_2_10_9_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.r suffix10435 = some suffix10436 := by decide +kernel

private theorem ok_root_2_10_9_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.l suffix10436 = some suffix10468 := by decide +kernel

private theorem ok_root_2_10_9_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.r suffix10468 = some suffix10484 := by decide +kernel

private theorem ok_root_2_10_9_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.l suffix10484 = some suffix10515 := by decide +kernel

private theorem ok_root_2_10_9_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.r suffix10515 = some suffix10526 := by decide +kernel

private theorem ok_root_2_10_9_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.l suffix10526 = some suffix10559 := by decide +kernel

private theorem ok_root_2_10_9_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.r suffix10559 = some suffix10589 := by decide +kernel

private theorem ok_root_2_10_9_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.l suffix10589 = some suffix10622 := by decide +kernel

private theorem ok_root_2_10_9_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.r suffix10622 = some suffix10654 := by decide +kernel

private theorem ok_root_2_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_2.r T4_10.l T5_9.l suffix10082 = some suffix10654 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.l T3_2.r T4_10.l T5_9.l suffix10083 = some suffix10654
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10428)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10111)
            · exact ok_root_2_10_9_b20_b0
            · exact ok_root_2_10_9_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10136)
            · exact ok_root_2_10_9_b20_b2
            · exact ok_root_2_10_9_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10167)
            · exact ok_root_2_10_9_b20_b4
            · exact ok_root_2_10_9_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10169)
            · exact ok_root_2_10_9_b20_b6
            · exact ok_root_2_10_9_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10296)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10203)
            · exact ok_root_2_10_9_b20_b8
            · exact ok_root_2_10_9_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10267)
            · exact ok_root_2_10_9_b20_b10
            · exact ok_root_2_10_9_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10329)
            · exact ok_root_2_10_9_b20_b12
            · exact ok_root_2_10_9_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10395)
            · exact ok_root_2_10_9_b20_b14
            · exact ok_root_2_10_9_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10436)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10429)
            · exact ok_root_2_10_9_b20_b16
            · exact ok_root_2_10_9_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10431)
            · exact ok_root_2_10_9_b20_b18
            · exact ok_root_2_10_9_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10433)
            · exact ok_root_2_10_9_b20_b20
            · exact ok_root_2_10_9_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10435)
            · exact ok_root_2_10_9_b20_b22
            · exact ok_root_2_10_9_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10526)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10468)
            · exact ok_root_2_10_9_b20_b24
            · exact ok_root_2_10_9_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10515)
            · exact ok_root_2_10_9_b20_b26
            · exact ok_root_2_10_9_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10559)
            · exact ok_root_2_10_9_b20_b28
            · exact ok_root_2_10_9_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10622)
            · exact ok_root_2_10_9_b20_b30
            · exact ok_root_2_10_9_b20_b31

private theorem ok_root_2_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_2.r T4_10.l T5_9.r suffix10654 = some suffix10662 := by decide +kernel

private theorem ok_root_2_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_2.r T4_10.r T5_9.l suffix10662 = some suffix10816 := by decide +kernel

private theorem ok_root_2_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_2.r T4_10.r T5_9.r suffix10816 = some suffix10819 := by decide +kernel

private theorem ok_root_2_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.l T4_10.l T5_9.l suffix10819 = some suffix10994 := by decide +kernel

private theorem ok_root_2_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.l T4_10.l T5_9.r suffix10994 = some suffix10999 := by decide +kernel

private theorem ok_root_2_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.l T4_10.r T5_9.l suffix10999 = some suffix11007 := by decide +kernel

private theorem ok_root_2_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.l T4_10.r T5_9.r suffix11007 = some suffix11008 := by decide +kernel

private theorem ok_root_2_10_9_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.l suffix11009 = some suffix11042 := by decide +kernel

private theorem ok_root_2_10_9_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.r suffix11042 = some suffix11075 := by decide +kernel

private theorem ok_root_2_10_9_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.l suffix11075 = some suffix11108 := by decide +kernel

private theorem ok_root_2_10_9_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.r suffix11108 = some suffix11141 := by decide +kernel

private theorem ok_root_2_10_9_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.l suffix11141 = some suffix11174 := by decide +kernel

private theorem ok_root_2_10_9_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.r suffix11174 = some suffix11207 := by decide +kernel

private theorem ok_root_2_10_9_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.l suffix11207 = some suffix11240 := by decide +kernel

private theorem ok_root_2_10_9_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.r suffix11240 = some suffix11273 := by decide +kernel

private theorem ok_root_2_10_9_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.l suffix11273 = some suffix11306 := by decide +kernel

private theorem ok_root_2_10_9_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.r suffix11306 = some suffix11339 := by decide +kernel

private theorem ok_root_2_10_9_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.l suffix11339 = some suffix11372 := by decide +kernel

private theorem ok_root_2_10_9_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.r suffix11372 = some suffix11405 := by decide +kernel

private theorem ok_root_2_10_9_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.l suffix11405 = some suffix11438 := by decide +kernel

private theorem ok_root_2_10_9_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.r suffix11438 = some suffix11471 := by decide +kernel

private theorem ok_root_2_10_9_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.l suffix11471 = some suffix11504 := by decide +kernel

private theorem ok_root_2_10_9_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.r suffix11504 = some suffix11537 := by decide +kernel

private theorem ok_root_2_10_9_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.l suffix11537 = some suffix11570 := by decide +kernel

private theorem ok_root_2_10_9_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.r suffix11570 = some suffix11600 := by decide +kernel

private theorem ok_root_2_10_9_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.l suffix11600 = some suffix11633 := by decide +kernel

private theorem ok_root_2_10_9_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.r suffix11633 = some suffix11664 := by decide +kernel

private theorem ok_root_2_10_9_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.l suffix11664 = some suffix11697 := by decide +kernel

private theorem ok_root_2_10_9_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.r suffix11697 = some suffix11730 := by decide +kernel

private theorem ok_root_2_10_9_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.l suffix11730 = some suffix11763 := by decide +kernel

private theorem ok_root_2_10_9_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.r suffix11763 = some suffix11796 := by decide +kernel

private theorem ok_root_2_10_9_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.l suffix11796 = some suffix11826 := by decide +kernel

private theorem ok_root_2_10_9_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.r suffix11826 = some suffix11853 := by decide +kernel

private theorem ok_root_2_10_9_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.l suffix11853 = some suffix11884 := by decide +kernel

private theorem ok_root_2_10_9_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.r suffix11884 = some suffix11916 := by decide +kernel

private theorem ok_root_2_10_9_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.l suffix11916 = some suffix11949 := by decide +kernel

private theorem ok_root_2_10_9_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.r suffix11949 = some suffix11982 := by decide +kernel

private theorem ok_root_2_10_9_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.l suffix11982 = some suffix12015 := by decide +kernel

private theorem ok_root_2_10_9_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.r suffix12015 = some suffix12048 := by decide +kernel

private theorem ok_root_2_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.r T4_10.l T5_9.l suffix11008 = some suffix12048 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_2.r T4_10.l T5_9.l suffix11009 = some suffix12048
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11537)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11273)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11042)
            · exact ok_root_2_10_9_b28_b0
            · exact ok_root_2_10_9_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11108)
            · exact ok_root_2_10_9_b28_b2
            · exact ok_root_2_10_9_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11174)
            · exact ok_root_2_10_9_b28_b4
            · exact ok_root_2_10_9_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11240)
            · exact ok_root_2_10_9_b28_b6
            · exact ok_root_2_10_9_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11306)
            · exact ok_root_2_10_9_b28_b8
            · exact ok_root_2_10_9_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11372)
            · exact ok_root_2_10_9_b28_b10
            · exact ok_root_2_10_9_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11438)
            · exact ok_root_2_10_9_b28_b12
            · exact ok_root_2_10_9_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11504)
            · exact ok_root_2_10_9_b28_b14
            · exact ok_root_2_10_9_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11796)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11664)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11570)
            · exact ok_root_2_10_9_b28_b16
            · exact ok_root_2_10_9_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11633)
            · exact ok_root_2_10_9_b28_b18
            · exact ok_root_2_10_9_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11697)
            · exact ok_root_2_10_9_b28_b20
            · exact ok_root_2_10_9_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11763)
            · exact ok_root_2_10_9_b28_b22
            · exact ok_root_2_10_9_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11826)
            · exact ok_root_2_10_9_b28_b24
            · exact ok_root_2_10_9_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11884)
            · exact ok_root_2_10_9_b28_b26
            · exact ok_root_2_10_9_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11949)
            · exact ok_root_2_10_9_b28_b28
            · exact ok_root_2_10_9_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12015)
            · exact ok_root_2_10_9_b28_b30
            · exact ok_root_2_10_9_b28_b31

private theorem ok_root_2_10_9_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.r.l suffix12049 = some suffix12071 := by decide +kernel

private theorem ok_root_2_10_9_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.r.r suffix12071 = some suffix12071 := by decide +kernel

private theorem ok_root_2_10_9_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.r.l suffix12071 = some suffix12089 := by decide +kernel

private theorem ok_root_2_10_9_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.r.r suffix12089 = some suffix12089 := by decide +kernel

private theorem ok_root_2_10_9_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.r.l suffix12089 = some suffix12122 := by decide +kernel

private theorem ok_root_2_10_9_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.r.r suffix12122 = some suffix12123 := by decide +kernel

private theorem ok_root_2_10_9_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.r.l suffix12123 = some suffix12156 := by decide +kernel

private theorem ok_root_2_10_9_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.r.r suffix12156 = some suffix12157 := by decide +kernel

private theorem ok_root_2_10_9_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.r.l suffix12157 = some suffix12179 := by decide +kernel

private theorem ok_root_2_10_9_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.r.r suffix12179 = some suffix12180 := by decide +kernel

private theorem ok_root_2_10_9_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.r.l suffix12180 = some suffix12203 := by decide +kernel

private theorem ok_root_2_10_9_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.r.r suffix12203 = some suffix12204 := by decide +kernel

private theorem ok_root_2_10_9_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.r.l suffix12204 = some suffix12237 := by decide +kernel

private theorem ok_root_2_10_9_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.r.r suffix12237 = some suffix12238 := by decide +kernel

private theorem ok_root_2_10_9_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.r.l suffix12238 = some suffix12271 := by decide +kernel

private theorem ok_root_2_10_9_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.r.r suffix12271 = some suffix12272 := by decide +kernel

private theorem ok_root_2_10_9_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.r.l suffix12272 = some suffix12273 := by decide +kernel

private theorem ok_root_2_10_9_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.r.r suffix12273 = some suffix12273 := by decide +kernel

private theorem ok_root_2_10_9_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.r.l suffix12273 = some suffix12283 := by decide +kernel

private theorem ok_root_2_10_9_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.r.r suffix12283 = some suffix12283 := by decide +kernel

private theorem ok_root_2_10_9_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.r.l suffix12283 = some suffix12310 := by decide +kernel

private theorem ok_root_2_10_9_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.r.r suffix12310 = some suffix12311 := by decide +kernel

private theorem ok_root_2_10_9_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.r.l suffix12311 = some suffix12342 := by decide +kernel

private theorem ok_root_2_10_9_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.r.r suffix12342 = some suffix12343 := by decide +kernel

private theorem ok_root_2_10_9_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.r.l suffix12343 = some suffix12350 := by decide +kernel

private theorem ok_root_2_10_9_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.r.r suffix12350 = some suffix12350 := by decide +kernel

private theorem ok_root_2_10_9_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.r.l suffix12350 = some suffix12366 := by decide +kernel

private theorem ok_root_2_10_9_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.r.r suffix12366 = some suffix12367 := by decide +kernel

private theorem ok_root_2_10_9_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.r.l suffix12367 = some suffix12392 := by decide +kernel

private theorem ok_root_2_10_9_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.r.r suffix12392 = some suffix12393 := by decide +kernel

private theorem ok_root_2_10_9_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.r.l suffix12393 = some suffix12426 := by decide +kernel

private theorem ok_root_2_10_9_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.r.r suffix12426 = some suffix12427 := by decide +kernel

private theorem ok_root_2_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.r T4_10.l T5_9.r suffix12048 = some suffix12427 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_2.r T4_10.l T5_9.r suffix12049 = some suffix12427
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12272)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12071)
            · exact ok_root_2_10_9_b29_b0
            · exact ok_root_2_10_9_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12089)
            · exact ok_root_2_10_9_b29_b2
            · exact ok_root_2_10_9_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12122)
            · exact ok_root_2_10_9_b29_b4
            · exact ok_root_2_10_9_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12156)
            · exact ok_root_2_10_9_b29_b6
            · exact ok_root_2_10_9_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12179)
            · exact ok_root_2_10_9_b29_b8
            · exact ok_root_2_10_9_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12203)
            · exact ok_root_2_10_9_b29_b10
            · exact ok_root_2_10_9_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12237)
            · exact ok_root_2_10_9_b29_b12
            · exact ok_root_2_10_9_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12271)
            · exact ok_root_2_10_9_b29_b14
            · exact ok_root_2_10_9_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12343)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12283)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12273)
            · exact ok_root_2_10_9_b29_b16
            · exact ok_root_2_10_9_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12283)
            · exact ok_root_2_10_9_b29_b18
            · exact ok_root_2_10_9_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12310)
            · exact ok_root_2_10_9_b29_b20
            · exact ok_root_2_10_9_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12342)
            · exact ok_root_2_10_9_b29_b22
            · exact ok_root_2_10_9_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12350)
            · exact ok_root_2_10_9_b29_b24
            · exact ok_root_2_10_9_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12366)
            · exact ok_root_2_10_9_b29_b26
            · exact ok_root_2_10_9_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12392)
            · exact ok_root_2_10_9_b29_b28
            · exact ok_root_2_10_9_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12426)
            · exact ok_root_2_10_9_b29_b30
            · exact ok_root_2_10_9_b29_b31

private theorem ok_root_2_10_9_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.r.l T5_9.l.l suffix12428 = some suffix12456 := by decide +kernel

private theorem ok_root_2_10_9_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.r.l T5_9.l.r suffix12456 = some suffix12478 := by decide +kernel

private theorem ok_root_2_10_9_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.r.r T5_9.l.l suffix12478 = some suffix12479 := by decide +kernel

private theorem ok_root_2_10_9_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.r.r T5_9.l.r suffix12479 = some suffix12480 := by decide +kernel

private theorem ok_root_2_10_9_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.r.l T5_9.l.l suffix12480 = some suffix12513 := by decide +kernel

private theorem ok_root_2_10_9_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.r.l T5_9.l.r suffix12513 = some suffix12546 := by decide +kernel

private theorem ok_root_2_10_9_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.r.r T5_9.l.l suffix12546 = some suffix12547 := by decide +kernel

private theorem ok_root_2_10_9_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.r.r T5_9.l.r suffix12547 = some suffix12548 := by decide +kernel

private theorem ok_root_2_10_9_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.r.l T5_9.l.l suffix12548 = some suffix12549 := by decide +kernel

private theorem ok_root_2_10_9_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.r.l T5_9.l.r suffix12549 = some suffix12566 := by decide +kernel

private theorem ok_root_2_10_9_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.r.r T5_9.l.l suffix12566 = some suffix12566 := by decide +kernel

private theorem ok_root_2_10_9_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.r.r T5_9.l.r suffix12566 = some suffix12567 := by decide +kernel

private theorem ok_root_2_10_9_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.r.l T5_9.l.l suffix12567 = some suffix12596 := by decide +kernel

private theorem ok_root_2_10_9_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.r.l T5_9.l.r suffix12596 = some suffix12629 := by decide +kernel

private theorem ok_root_2_10_9_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.r.r T5_9.l.l suffix12629 = some suffix12630 := by decide +kernel

private theorem ok_root_2_10_9_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.r.r T5_9.l.r suffix12630 = some suffix12631 := by decide +kernel

private theorem ok_root_2_10_9_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.r.l T5_9.l.l suffix12631 = some suffix12659 := by decide +kernel

private theorem ok_root_2_10_9_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.r.l T5_9.l.r suffix12659 = some suffix12678 := by decide +kernel

private theorem ok_root_2_10_9_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.r.r T5_9.l.l suffix12678 = some suffix12679 := by decide +kernel

private theorem ok_root_2_10_9_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.r.r T5_9.l.r suffix12679 = some suffix12680 := by decide +kernel

private theorem ok_root_2_10_9_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.r.l T5_9.l.l suffix12680 = some suffix12713 := by decide +kernel

private theorem ok_root_2_10_9_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.r.l T5_9.l.r suffix12713 = some suffix12746 := by decide +kernel

private theorem ok_root_2_10_9_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.r.r T5_9.l.l suffix12746 = some suffix12747 := by decide +kernel

private theorem ok_root_2_10_9_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.r.r T5_9.l.r suffix12747 = some suffix12764 := by decide +kernel

private theorem ok_root_2_10_9_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.r.l T5_9.l.l suffix12764 = some suffix12778 := by decide +kernel

private theorem ok_root_2_10_9_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.r.l T5_9.l.r suffix12778 = some suffix12797 := by decide +kernel

private theorem ok_root_2_10_9_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.r.r T5_9.l.l suffix12797 = some suffix12798 := by decide +kernel

private theorem ok_root_2_10_9_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.r.r T5_9.l.r suffix12798 = some suffix12799 := by decide +kernel

private theorem ok_root_2_10_9_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.r.l T5_9.l.l suffix12799 = some suffix12829 := by decide +kernel

private theorem ok_root_2_10_9_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.r.l T5_9.l.r suffix12829 = some suffix12862 := by decide +kernel

private theorem ok_root_2_10_9_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.r.r T5_9.l.l suffix12862 = some suffix12863 := by decide +kernel

private theorem ok_root_2_10_9_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.r.r T5_9.l.r suffix12863 = some suffix12881 := by decide +kernel

private theorem ok_root_2_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.r T4_10.r T5_9.l suffix12427 = some suffix12881 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_2.r T4_10.r T5_9.l suffix12428 = some suffix12881
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12631)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12548)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12480)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12456)
            · exact ok_root_2_10_9_b30_b0
            · exact ok_root_2_10_9_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12479)
            · exact ok_root_2_10_9_b30_b2
            · exact ok_root_2_10_9_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12546)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12513)
            · exact ok_root_2_10_9_b30_b4
            · exact ok_root_2_10_9_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12547)
            · exact ok_root_2_10_9_b30_b6
            · exact ok_root_2_10_9_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12549)
            · exact ok_root_2_10_9_b30_b8
            · exact ok_root_2_10_9_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12566)
            · exact ok_root_2_10_9_b30_b10
            · exact ok_root_2_10_9_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
            · exact ok_root_2_10_9_b30_b12
            · exact ok_root_2_10_9_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12630)
            · exact ok_root_2_10_9_b30_b14
            · exact ok_root_2_10_9_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12764)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12680)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12659)
            · exact ok_root_2_10_9_b30_b16
            · exact ok_root_2_10_9_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12679)
            · exact ok_root_2_10_9_b30_b18
            · exact ok_root_2_10_9_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12713)
            · exact ok_root_2_10_9_b30_b20
            · exact ok_root_2_10_9_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12747)
            · exact ok_root_2_10_9_b30_b22
            · exact ok_root_2_10_9_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12799)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12778)
            · exact ok_root_2_10_9_b30_b24
            · exact ok_root_2_10_9_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12798)
            · exact ok_root_2_10_9_b30_b26
            · exact ok_root_2_10_9_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12829)
            · exact ok_root_2_10_9_b30_b28
            · exact ok_root_2_10_9_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12863)
            · exact ok_root_2_10_9_b30_b30
            · exact ok_root_2_10_9_b30_b31

private theorem ok_root_2_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.r T4_10.r T5_9.r suffix12881 = some suffix12976 := by decide +kernel

private theorem ok_root_2_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_2.v).add T4_10.v).add T5_9.v) T1_8 T2_1 T3_2 T4_10 T5_9 suffix8561 = some suffix12976 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_2 T4_10 T5_9 suffix8562 = some suffix12976
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9969)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9002)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8661)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8659)
            · exact ok_root_2_10_9_b0
            · exact ok_root_2_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8661)
            · exact ok_root_2_10_9_b2
            · exact ok_root_2_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8987)
            · exact ok_root_2_10_9_b4
            · exact ok_root_2_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9001)
            · exact ok_root_2_10_9_b6
            · exact ok_root_2_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9161)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
            · exact ok_root_2_10_9_b8
            · exact ok_root_2_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9161)
            · exact ok_root_2_10_9_b10
            · exact ok_root_2_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9814)
            · exact ok_root_2_10_9_b12
            · exact ok_root_2_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9965)
            · exact ok_root_2_10_9_b14
            · exact ok_root_2_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10819)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10077)
            · exact ok_root_2_10_9_b16
            · exact ok_root_2_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10082)
            · exact ok_root_2_10_9_b18
            · exact ok_root_2_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10654)
            · exact ok_root_2_10_9_b20
            · exact ok_root_2_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10816)
            · exact ok_root_2_10_9_b22
            · exact ok_root_2_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11008)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10994)
            · exact ok_root_2_10_9_b24
            · exact ok_root_2_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11007)
            · exact ok_root_2_10_9_b26
            · exact ok_root_2_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12048)
            · exact ok_root_2_10_9_b28
            · exact ok_root_2_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12881)
            · exact ok_root_2_10_9_b30
            · exact ok_root_2_10_9_b31

private theorem ok_root_2_10_10 : run_root_2_10 T5_10 suffix12976 = some suffix12980 := by decide +kernel

private theorem ok_root_2_10_11 : run_root_2_10 T5_11 suffix12980 = some suffix12980 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix6621 = some suffix12980 := by
  have h12 : allH [] run_root_2_10 suffix12980 = some suffix12980 := rfl
  have h11 := prepend (f := run_root_2_10) ok_root_2_10_11 h12
  have h10 := prepend (f := run_root_2_10) ok_root_2_10_10 h11
  have h9 := prepend (f := run_root_2_10) ok_root_2_10_9 h10
  have h8 := prepend (f := run_root_2_10) ok_root_2_10_8 h9
  have h7 := prepend (f := run_root_2_10) ok_root_2_10_7 h8
  have h6 := prepend (f := run_root_2_10) ok_root_2_10_6 h7
  have h5 := prepend (f := run_root_2_10) ok_root_2_10_5 h6
  have h4 := prepend (f := run_root_2_10) ok_root_2_10_4 h5
  have h3 := prepend (f := run_root_2_10) ok_root_2_10_3 h4
  have h2 := prepend (f := run_root_2_10) ok_root_2_10_2 h3
  have h1 := prepend (f := run_root_2_10) ok_root_2_10_1 h2
  have h0 := prepend (f := run_root_2_10) ok_root_2_10_0 h1
  exact h0

private theorem ok_root_2_11 : run_root_2 T4_11 suffix12980 = some suffix12990 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix2999 = some suffix12990 := by
  have h12 : allH [] run_root_2 suffix12990 = some suffix12990 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_1.v).add T3_3.v).add v.v) T1_8 T2_1 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix12990 = some suffix12992 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix12992 = some suffix12994 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix12994 = some suffix12996 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix12996 = some suffix13004 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix13004 = some suffix13018 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix13018 = some suffix13023 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix13023 = some suffix13023 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix13023 = some suffix13023 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix13023 = some suffix13023 := by decide +kernel

private noncomputable def run_root_3_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_3.v).add T4_9.v).add v.v) T1_8 T2_1 T3_3 T4_9 v

private theorem ok_root_3_9_0 : run_root_3_9 T5_0 suffix13023 = some suffix13023 := by decide +kernel

private theorem ok_root_3_9_1 : run_root_3_9 T5_1 suffix13023 = some suffix13023 := by decide +kernel

private theorem ok_root_3_9_2 : run_root_3_9 T5_2 suffix13023 = some suffix13023 := by decide +kernel

private theorem ok_root_3_9_3 : run_root_3_9 T5_3 suffix13023 = some suffix13023 := by decide +kernel

private theorem ok_root_3_9_4 : run_root_3_9 T5_4 suffix13023 = some suffix13023 := by decide +kernel

private theorem ok_root_3_9_5 : run_root_3_9 T5_5 suffix13023 = some suffix13023 := by decide +kernel

private theorem ok_root_3_9_6 : run_root_3_9 T5_6 suffix13023 = some suffix13023 := by decide +kernel

private theorem ok_root_3_9_7 : run_root_3_9 T5_7 suffix13023 = some suffix13023 := by decide +kernel

private theorem ok_root_3_9_8 : run_root_3_9 T5_8 suffix13023 = some suffix13102 := by decide +kernel

private theorem ok_root_3_9_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.l T4_9.l T5_9.l suffix13103 = some suffix13103 := by decide +kernel

private theorem ok_root_3_9_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.l T4_9.l T5_9.r suffix13103 = some suffix13103 := by decide +kernel

private theorem ok_root_3_9_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.l T4_9.r T5_9.l suffix13103 = some suffix13148 := by decide +kernel

private theorem ok_root_3_9_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.l T4_9.r T5_9.r suffix13148 = some suffix13150 := by decide +kernel

private theorem ok_root_3_9_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.r T4_9.l T5_9.l suffix13150 = some suffix13150 := by decide +kernel

private theorem ok_root_3_9_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.r T4_9.l T5_9.r suffix13150 = some suffix13150 := by decide +kernel

private theorem ok_root_3_9_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.r T4_9.r T5_9.l suffix13150 = some suffix13150 := by decide +kernel

private theorem ok_root_3_9_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.r T4_9.r T5_9.r suffix13150 = some suffix13150 := by decide +kernel

private theorem ok_root_3_9_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.l T4_9.l T5_9.l suffix13150 = some suffix13151 := by decide +kernel

private theorem ok_root_3_9_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.l T4_9.l T5_9.r suffix13151 = some suffix13151 := by decide +kernel

private theorem ok_root_3_9_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.l T4_9.r T5_9.l suffix13151 = some suffix13280 := by decide +kernel

private theorem ok_root_3_9_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.l T4_9.r T5_9.r suffix13280 = some suffix13294 := by decide +kernel

private theorem ok_root_3_9_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.r T4_9.l T5_9.l suffix13294 = some suffix13294 := by decide +kernel

private theorem ok_root_3_9_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.r T4_9.l T5_9.r suffix13294 = some suffix13294 := by decide +kernel

private theorem ok_root_3_9_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.r T4_9.r T5_9.l suffix13294 = some suffix13295 := by decide +kernel

private theorem ok_root_3_9_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.r T4_9.r T5_9.r suffix13295 = some suffix13296 := by decide +kernel

private theorem ok_root_3_9_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.l T4_9.l T5_9.l suffix13296 = some suffix13296 := by decide +kernel

private theorem ok_root_3_9_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.l T4_9.l T5_9.r suffix13296 = some suffix13296 := by decide +kernel

private theorem ok_root_3_9_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.l T4_9.r T5_9.l suffix13296 = some suffix13332 := by decide +kernel

private theorem ok_root_3_9_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.l T4_9.r T5_9.r suffix13332 = some suffix13333 := by decide +kernel

private theorem ok_root_3_9_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.r T4_9.l T5_9.l suffix13333 = some suffix13333 := by decide +kernel

private theorem ok_root_3_9_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.r T4_9.l T5_9.r suffix13333 = some suffix13333 := by decide +kernel

private theorem ok_root_3_9_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.r T4_9.r T5_9.l suffix13333 = some suffix13334 := by decide +kernel

private theorem ok_root_3_9_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.r T4_9.r T5_9.r suffix13334 = some suffix13334 := by decide +kernel

private theorem ok_root_3_9_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.l T4_9.l T5_9.l suffix13334 = some suffix13334 := by decide +kernel

private theorem ok_root_3_9_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.l T4_9.l T5_9.r suffix13334 = some suffix13334 := by decide +kernel

private theorem ok_root_3_9_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.l T4_9.r T5_9.l suffix13334 = some suffix13478 := by decide +kernel

private theorem ok_root_3_9_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.l T4_9.r T5_9.r suffix13478 = some suffix13493 := by decide +kernel

private theorem ok_root_3_9_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.r T4_9.l T5_9.l suffix13493 = some suffix13493 := by decide +kernel

private theorem ok_root_3_9_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.r T4_9.l T5_9.r suffix13493 = some suffix13493 := by decide +kernel

private theorem ok_root_3_9_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.r T4_9.r T5_9.l suffix13493 = some suffix13494 := by decide +kernel

private theorem ok_root_3_9_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.r T4_9.r T5_9.r suffix13494 = some suffix13495 := by decide +kernel

private theorem ok_root_3_9_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_3.v).add T4_9.v).add T5_9.v) T1_8 T2_1 T3_3 T4_9 T5_9 suffix13102 = some suffix13495 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_3 T4_9 T5_9 suffix13103 = some suffix13495
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13296)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13150)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13103)
            · exact ok_root_3_9_9_b0
            · exact ok_root_3_9_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13148)
            · exact ok_root_3_9_9_b2
            · exact ok_root_3_9_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13150)
            · exact ok_root_3_9_9_b4
            · exact ok_root_3_9_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13150)
            · exact ok_root_3_9_9_b6
            · exact ok_root_3_9_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13294)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13151)
            · exact ok_root_3_9_9_b8
            · exact ok_root_3_9_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13280)
            · exact ok_root_3_9_9_b10
            · exact ok_root_3_9_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13294)
            · exact ok_root_3_9_9_b12
            · exact ok_root_3_9_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13295)
            · exact ok_root_3_9_9_b14
            · exact ok_root_3_9_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13334)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13296)
            · exact ok_root_3_9_9_b16
            · exact ok_root_3_9_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13332)
            · exact ok_root_3_9_9_b18
            · exact ok_root_3_9_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13333)
            · exact ok_root_3_9_9_b20
            · exact ok_root_3_9_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13334)
            · exact ok_root_3_9_9_b22
            · exact ok_root_3_9_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13334)
            · exact ok_root_3_9_9_b24
            · exact ok_root_3_9_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13478)
            · exact ok_root_3_9_9_b26
            · exact ok_root_3_9_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13493)
            · exact ok_root_3_9_9_b28
            · exact ok_root_3_9_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13494)
            · exact ok_root_3_9_9_b30
            · exact ok_root_3_9_9_b31

private theorem ok_root_3_9_10 : run_root_3_9 T5_10 suffix13495 = some suffix13498 := by decide +kernel

private theorem ok_root_3_9_11 : run_root_3_9 T5_11 suffix13498 = some suffix13499 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix13023 = some suffix13499 := by
  have h12 : allH [] run_root_3_9 suffix13499 = some suffix13499 := rfl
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

private noncomputable def run_root_3_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_3.v).add T4_10.v).add v.v) T1_8 T2_1 T3_3 T4_10 v

private theorem ok_root_3_10_0 : run_root_3_10 T5_0 suffix13499 = some suffix13499 := by decide +kernel

private theorem ok_root_3_10_1 : run_root_3_10 T5_1 suffix13499 = some suffix13499 := by decide +kernel

private theorem ok_root_3_10_2 : run_root_3_10 T5_2 suffix13499 = some suffix13499 := by decide +kernel

private theorem ok_root_3_10_3 : run_root_3_10 T5_3 suffix13499 = some suffix13499 := by decide +kernel

private theorem ok_root_3_10_4 : run_root_3_10 T5_4 suffix13499 = some suffix13499 := by decide +kernel

private theorem ok_root_3_10_5 : run_root_3_10 T5_5 suffix13499 = some suffix13499 := by decide +kernel

private theorem ok_root_3_10_6 : run_root_3_10 T5_6 suffix13499 = some suffix13499 := by decide +kernel

private theorem ok_root_3_10_7 : run_root_3_10 T5_7 suffix13499 = some suffix13499 := by decide +kernel

private theorem ok_root_3_10_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_3.l T4_10.l T5_8.l suffix13500 = some suffix13500 := by decide +kernel

private theorem ok_root_3_10_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_3.l T4_10.l T5_8.r suffix13500 = some suffix13538 := by decide +kernel

private theorem ok_root_3_10_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_3.l T4_10.r T5_8.l suffix13538 = some suffix13538 := by decide +kernel

private theorem ok_root_3_10_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_3.l T4_10.r T5_8.r suffix13538 = some suffix13539 := by decide +kernel

private theorem ok_root_3_10_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_3.r T4_10.l T5_8.l suffix13539 = some suffix13539 := by decide +kernel

private theorem ok_root_3_10_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_3.r T4_10.l T5_8.r suffix13539 = some suffix13539 := by decide +kernel

private theorem ok_root_3_10_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_3.r T4_10.r T5_8.l suffix13539 = some suffix13539 := by decide +kernel

private theorem ok_root_3_10_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_3.r T4_10.r T5_8.r suffix13539 = some suffix13539 := by decide +kernel

private theorem ok_root_3_10_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_3.l T4_10.l T5_8.l suffix13539 = some suffix13539 := by decide +kernel

private theorem ok_root_3_10_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_3.l T4_10.l T5_8.r suffix13539 = some suffix13578 := by decide +kernel

private theorem ok_root_3_10_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_3.l T4_10.r T5_8.l suffix13578 = some suffix13578 := by decide +kernel

private theorem ok_root_3_10_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_3.l T4_10.r T5_8.r suffix13578 = some suffix13579 := by decide +kernel

private theorem ok_root_3_10_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_3.r T4_10.l T5_8.l suffix13579 = some suffix13579 := by decide +kernel

private theorem ok_root_3_10_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_3.r T4_10.l T5_8.r suffix13579 = some suffix13579 := by decide +kernel

private theorem ok_root_3_10_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_3.r T4_10.r T5_8.l suffix13579 = some suffix13579 := by decide +kernel

private theorem ok_root_3_10_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_3.r T4_10.r T5_8.r suffix13579 = some suffix13579 := by decide +kernel

private theorem ok_root_3_10_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_3.l T4_10.l T5_8.l suffix13579 = some suffix13580 := by decide +kernel

private theorem ok_root_3_10_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_3.l T4_10.l T5_8.r suffix13580 = some suffix13722 := by decide +kernel

private theorem ok_root_3_10_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_3.l T4_10.r T5_8.l suffix13722 = some suffix13722 := by decide +kernel

private theorem ok_root_3_10_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_3.l T4_10.r T5_8.r suffix13722 = some suffix13735 := by decide +kernel

private theorem ok_root_3_10_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_3.r T4_10.l T5_8.l suffix13735 = some suffix13735 := by decide +kernel

private theorem ok_root_3_10_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_3.r T4_10.l T5_8.r suffix13735 = some suffix13736 := by decide +kernel

private theorem ok_root_3_10_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_3.r T4_10.r T5_8.l suffix13736 = some suffix13736 := by decide +kernel

private theorem ok_root_3_10_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_3.r T4_10.r T5_8.r suffix13736 = some suffix13736 := by decide +kernel

private theorem ok_root_3_10_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_3.l T4_10.l T5_8.l suffix13736 = some suffix13736 := by decide +kernel

private theorem ok_root_3_10_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_3.l T4_10.l T5_8.r suffix13736 = some suffix13884 := by decide +kernel

private theorem ok_root_3_10_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_3.l T4_10.r T5_8.l suffix13884 = some suffix13884 := by decide +kernel

private theorem ok_root_3_10_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_3.l T4_10.r T5_8.r suffix13884 = some suffix13894 := by decide +kernel

private theorem ok_root_3_10_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_3.r T4_10.l T5_8.l suffix13894 = some suffix13894 := by decide +kernel

private theorem ok_root_3_10_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_3.r T4_10.l T5_8.r suffix13894 = some suffix13895 := by decide +kernel

private theorem ok_root_3_10_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_3.r T4_10.r T5_8.l suffix13895 = some suffix13895 := by decide +kernel

private theorem ok_root_3_10_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_3.r T4_10.r T5_8.r suffix13895 = some suffix13896 := by decide +kernel

private theorem ok_root_3_10_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_3.v).add T4_10.v).add T5_8.v) T1_8 T2_1 T3_3 T4_10 T5_8 suffix13499 = some suffix13896 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_3 T4_10 T5_8 suffix13500 = some suffix13896
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13579)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13500)
            · exact ok_root_3_10_8_b0
            · exact ok_root_3_10_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13538)
            · exact ok_root_3_10_8_b2
            · exact ok_root_3_10_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
            · exact ok_root_3_10_8_b4
            · exact ok_root_3_10_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
            · exact ok_root_3_10_8_b6
            · exact ok_root_3_10_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13579)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
            · exact ok_root_3_10_8_b8
            · exact ok_root_3_10_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13578)
            · exact ok_root_3_10_8_b10
            · exact ok_root_3_10_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13579)
            · exact ok_root_3_10_8_b12
            · exact ok_root_3_10_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13579)
            · exact ok_root_3_10_8_b14
            · exact ok_root_3_10_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13580)
            · exact ok_root_3_10_8_b16
            · exact ok_root_3_10_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13722)
            · exact ok_root_3_10_8_b18
            · exact ok_root_3_10_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13735)
            · exact ok_root_3_10_8_b20
            · exact ok_root_3_10_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13736)
            · exact ok_root_3_10_8_b22
            · exact ok_root_3_10_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13884)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13736)
            · exact ok_root_3_10_8_b24
            · exact ok_root_3_10_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13884)
            · exact ok_root_3_10_8_b26
            · exact ok_root_3_10_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13894)
            · exact ok_root_3_10_8_b28
            · exact ok_root_3_10_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13895)
            · exact ok_root_3_10_8_b30
            · exact ok_root_3_10_8_b31

private theorem ok_root_3_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.l T4_10.l T5_9.l suffix13897 = some suffix13992 := by decide +kernel

private theorem ok_root_3_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.l T4_10.l T5_9.r suffix13992 = some suffix13996 := by decide +kernel

private theorem ok_root_3_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.l T4_10.r T5_9.l suffix13996 = some suffix13999 := by decide +kernel

private theorem ok_root_3_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.l T4_10.r T5_9.r suffix13999 = some suffix14000 := by decide +kernel

private theorem ok_root_3_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.r T4_10.l T5_9.l suffix14000 = some suffix14001 := by decide +kernel

private theorem ok_root_3_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.r T4_10.l T5_9.r suffix14001 = some suffix14001 := by decide +kernel

private theorem ok_root_3_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.r T4_10.r T5_9.l suffix14001 = some suffix14001 := by decide +kernel

private theorem ok_root_3_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.r T4_10.r T5_9.r suffix14001 = some suffix14001 := by decide +kernel

private theorem ok_root_3_10_9_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l suffix14002 = some suffix14003 := by decide +kernel

private theorem ok_root_3_10_9_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r suffix14003 = some suffix14004 := by decide +kernel

private theorem ok_root_3_10_9_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l suffix14004 = some suffix14005 := by decide +kernel

private theorem ok_root_3_10_9_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r suffix14005 = some suffix14006 := by decide +kernel

private theorem ok_root_3_10_9_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l suffix14006 = some suffix14007 := by decide +kernel

private theorem ok_root_3_10_9_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r suffix14007 = some suffix14008 := by decide +kernel

private theorem ok_root_3_10_9_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l suffix14008 = some suffix14008 := by decide +kernel

private theorem ok_root_3_10_9_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r suffix14008 = some suffix14008 := by decide +kernel

private theorem ok_root_3_10_9_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l suffix14008 = some suffix14009 := by decide +kernel

private theorem ok_root_3_10_9_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r suffix14009 = some suffix14010 := by decide +kernel

private theorem ok_root_3_10_9_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l suffix14010 = some suffix14011 := by decide +kernel

private theorem ok_root_3_10_9_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r suffix14011 = some suffix14012 := by decide +kernel

private theorem ok_root_3_10_9_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l suffix14012 = some suffix14012 := by decide +kernel

private theorem ok_root_3_10_9_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r suffix14012 = some suffix14013 := by decide +kernel

private theorem ok_root_3_10_9_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l suffix14013 = some suffix14013 := by decide +kernel

private theorem ok_root_3_10_9_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r suffix14013 = some suffix14013 := by decide +kernel

private theorem ok_root_3_10_9_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l suffix14013 = some suffix14046 := by decide +kernel

private theorem ok_root_3_10_9_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r suffix14046 = some suffix14079 := by decide +kernel

private theorem ok_root_3_10_9_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l suffix14079 = some suffix14110 := by decide +kernel

private theorem ok_root_3_10_9_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r suffix14110 = some suffix14143 := by decide +kernel

private theorem ok_root_3_10_9_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l suffix14143 = some suffix14159 := by decide +kernel

private theorem ok_root_3_10_9_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r suffix14159 = some suffix14182 := by decide +kernel

private theorem ok_root_3_10_9_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l suffix14182 = some suffix14192 := by decide +kernel

private theorem ok_root_3_10_9_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r suffix14192 = some suffix14210 := by decide +kernel

private theorem ok_root_3_10_9_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l suffix14210 = some suffix14235 := by decide +kernel

private theorem ok_root_3_10_9_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r suffix14235 = some suffix14268 := by decide +kernel

private theorem ok_root_3_10_9_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l suffix14268 = some suffix14295 := by decide +kernel

private theorem ok_root_3_10_9_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r suffix14295 = some suffix14328 := by decide +kernel

private theorem ok_root_3_10_9_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l suffix14328 = some suffix14335 := by decide +kernel

private theorem ok_root_3_10_9_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r suffix14335 = some suffix14357 := by decide +kernel

private theorem ok_root_3_10_9_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l suffix14357 = some suffix14358 := by decide +kernel

private theorem ok_root_3_10_9_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r suffix14358 = some suffix14380 := by decide +kernel

private theorem ok_root_3_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.l T4_10.l T5_9.l suffix14001 = some suffix14380 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_1.r T3_3.l T4_10.l T5_9.l suffix14002 = some suffix14380
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14013)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14008)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14006)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14003)
            · exact ok_root_3_10_9_b8_b0
            · exact ok_root_3_10_9_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14005)
            · exact ok_root_3_10_9_b8_b2
            · exact ok_root_3_10_9_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14007)
            · exact ok_root_3_10_9_b8_b4
            · exact ok_root_3_10_9_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14008)
            · exact ok_root_3_10_9_b8_b6
            · exact ok_root_3_10_9_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14009)
            · exact ok_root_3_10_9_b8_b8
            · exact ok_root_3_10_9_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14011)
            · exact ok_root_3_10_9_b8_b10
            · exact ok_root_3_10_9_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14012)
            · exact ok_root_3_10_9_b8_b12
            · exact ok_root_3_10_9_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14013)
            · exact ok_root_3_10_9_b8_b14
            · exact ok_root_3_10_9_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14210)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14046)
            · exact ok_root_3_10_9_b8_b16
            · exact ok_root_3_10_9_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14110)
            · exact ok_root_3_10_9_b8_b18
            · exact ok_root_3_10_9_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14159)
            · exact ok_root_3_10_9_b8_b20
            · exact ok_root_3_10_9_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14192)
            · exact ok_root_3_10_9_b8_b22
            · exact ok_root_3_10_9_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14328)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14235)
            · exact ok_root_3_10_9_b8_b24
            · exact ok_root_3_10_9_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14295)
            · exact ok_root_3_10_9_b8_b26
            · exact ok_root_3_10_9_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14335)
            · exact ok_root_3_10_9_b8_b28
            · exact ok_root_3_10_9_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14358)
            · exact ok_root_3_10_9_b8_b30
            · exact ok_root_3_10_9_b8_b31

private theorem ok_root_3_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.l T4_10.l T5_9.r suffix14380 = some suffix14522 := by decide +kernel

private theorem ok_root_3_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.l T4_10.r T5_9.l suffix14522 = some suffix14530 := by decide +kernel

private theorem ok_root_3_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.l T4_10.r T5_9.r suffix14530 = some suffix14537 := by decide +kernel

private theorem ok_root_3_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.r T4_10.l T5_9.l suffix14537 = some suffix14542 := by decide +kernel

private theorem ok_root_3_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.r T4_10.l T5_9.r suffix14542 = some suffix14548 := by decide +kernel

private theorem ok_root_3_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.r T4_10.r T5_9.l suffix14548 = some suffix14549 := by decide +kernel

private theorem ok_root_3_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.r T4_10.r T5_9.r suffix14549 = some suffix14550 := by decide +kernel

private theorem ok_root_3_10_9_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.l T3_3.l.l T4_10.l.l T5_9.l.l suffix14551 = some suffix14569 := by decide +kernel

private theorem ok_root_3_10_9_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.l T3_3.l.l T4_10.l.l T5_9.l.r suffix14569 = some suffix14570 := by decide +kernel

private theorem ok_root_3_10_9_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.l T3_3.l.l T4_10.l.r T5_9.l.l suffix14570 = some suffix14587 := by decide +kernel

private theorem ok_root_3_10_9_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.l T3_3.l.l T4_10.l.r T5_9.l.r suffix14587 = some suffix14588 := by decide +kernel

private theorem ok_root_3_10_9_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.l T3_3.l.r T4_10.l.l T5_9.l.l suffix14588 = some suffix14589 := by decide +kernel

private theorem ok_root_3_10_9_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.l T3_3.l.r T4_10.l.l T5_9.l.r suffix14589 = some suffix14590 := by decide +kernel

private theorem ok_root_3_10_9_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.l T3_3.l.r T4_10.l.r T5_9.l.l suffix14590 = some suffix14591 := by decide +kernel

private theorem ok_root_3_10_9_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.l T3_3.l.r T4_10.l.r T5_9.l.r suffix14591 = some suffix14592 := by decide +kernel

private theorem ok_root_3_10_9_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.r T3_3.l.l T4_10.l.l T5_9.l.l suffix14592 = some suffix14625 := by decide +kernel

private theorem ok_root_3_10_9_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.r T3_3.l.l T4_10.l.l T5_9.l.r suffix14625 = some suffix14658 := by decide +kernel

private theorem ok_root_3_10_9_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.r T3_3.l.l T4_10.l.r T5_9.l.l suffix14658 = some suffix14691 := by decide +kernel

private theorem ok_root_3_10_9_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.r T3_3.l.l T4_10.l.r T5_9.l.r suffix14691 = some suffix14724 := by decide +kernel

private theorem ok_root_3_10_9_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.r T3_3.l.r T4_10.l.l T5_9.l.l suffix14724 = some suffix14743 := by decide +kernel

private theorem ok_root_3_10_9_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.r T3_3.l.r T4_10.l.l T5_9.l.r suffix14743 = some suffix14760 := by decide +kernel

private theorem ok_root_3_10_9_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.l.r T3_3.l.r T4_10.l.r T5_9.l.l suffix14760 = some suffix14779 := by decide +kernel

private theorem ok_root_3_10_9_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.l.r T3_3.l.r T4_10.l.r T5_9.l.r suffix14779 = some suffix14801 := by decide +kernel

private theorem ok_root_3_10_9_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.l T3_3.l.l T4_10.l.l T5_9.l.l suffix14801 = some suffix14802 := by decide +kernel

private theorem ok_root_3_10_9_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.l T3_3.l.l T4_10.l.l T5_9.l.r suffix14802 = some suffix14803 := by decide +kernel

private theorem ok_root_3_10_9_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.l T3_3.l.l T4_10.l.r T5_9.l.l suffix14803 = some suffix14804 := by decide +kernel

private theorem ok_root_3_10_9_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.l T3_3.l.l T4_10.l.r T5_9.l.r suffix14804 = some suffix14805 := by decide +kernel

private theorem ok_root_3_10_9_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.l T3_3.l.r T4_10.l.l T5_9.l.l suffix14805 = some suffix14806 := by decide +kernel

private theorem ok_root_3_10_9_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.l T3_3.l.r T4_10.l.l T5_9.l.r suffix14806 = some suffix14806 := by decide +kernel

private theorem ok_root_3_10_9_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.l T3_3.l.r T4_10.l.r T5_9.l.l suffix14806 = some suffix14807 := by decide +kernel

private theorem ok_root_3_10_9_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.l T3_3.l.r T4_10.l.r T5_9.l.r suffix14807 = some suffix14808 := by decide +kernel

private theorem ok_root_3_10_9_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.r T3_3.l.l T4_10.l.l T5_9.l.l suffix14808 = some suffix14838 := by decide +kernel

private theorem ok_root_3_10_9_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.r T3_3.l.l T4_10.l.l T5_9.l.r suffix14838 = some suffix14867 := by decide +kernel

private theorem ok_root_3_10_9_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.r T3_3.l.l T4_10.l.r T5_9.l.l suffix14867 = some suffix14900 := by decide +kernel

private theorem ok_root_3_10_9_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.r T3_3.l.l T4_10.l.r T5_9.l.r suffix14900 = some suffix14933 := by decide +kernel

private theorem ok_root_3_10_9_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.r T3_3.l.r T4_10.l.l T5_9.l.l suffix14933 = some suffix14947 := by decide +kernel

private theorem ok_root_3_10_9_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.r T3_3.l.r T4_10.l.l T5_9.l.r suffix14947 = some suffix14948 := by decide +kernel

private theorem ok_root_3_10_9_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.l.r T3_3.l.r T4_10.l.r T5_9.l.l suffix14948 = some suffix14976 := by decide +kernel

private theorem ok_root_3_10_9_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.l.r T3_3.l.r T4_10.l.r T5_9.l.r suffix14976 = some suffix15004 := by decide +kernel

private theorem ok_root_3_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.l T4_10.l T5_9.l suffix14550 = some suffix15004 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.l T3_3.l T4_10.l T5_9.l suffix14551 = some suffix15004
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14801)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14592)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14569)
            · exact ok_root_3_10_9_b16_b0
            · exact ok_root_3_10_9_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14587)
            · exact ok_root_3_10_9_b16_b2
            · exact ok_root_3_10_9_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14589)
            · exact ok_root_3_10_9_b16_b4
            · exact ok_root_3_10_9_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14591)
            · exact ok_root_3_10_9_b16_b6
            · exact ok_root_3_10_9_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14625)
            · exact ok_root_3_10_9_b16_b8
            · exact ok_root_3_10_9_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14691)
            · exact ok_root_3_10_9_b16_b10
            · exact ok_root_3_10_9_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14743)
            · exact ok_root_3_10_9_b16_b12
            · exact ok_root_3_10_9_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14779)
            · exact ok_root_3_10_9_b16_b14
            · exact ok_root_3_10_9_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14808)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14802)
            · exact ok_root_3_10_9_b16_b16
            · exact ok_root_3_10_9_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14804)
            · exact ok_root_3_10_9_b16_b18
            · exact ok_root_3_10_9_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14806)
            · exact ok_root_3_10_9_b16_b20
            · exact ok_root_3_10_9_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14807)
            · exact ok_root_3_10_9_b16_b22
            · exact ok_root_3_10_9_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14838)
            · exact ok_root_3_10_9_b16_b24
            · exact ok_root_3_10_9_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14900)
            · exact ok_root_3_10_9_b16_b26
            · exact ok_root_3_10_9_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14947)
            · exact ok_root_3_10_9_b16_b28
            · exact ok_root_3_10_9_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14976)
            · exact ok_root_3_10_9_b16_b30
            · exact ok_root_3_10_9_b16_b31

private theorem ok_root_3_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.l T4_10.l T5_9.r suffix15004 = some suffix15013 := by decide +kernel

private theorem ok_root_3_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.l T4_10.r T5_9.l suffix15013 = some suffix15167 := by decide +kernel

private theorem ok_root_3_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.l T4_10.r T5_9.r suffix15167 = some suffix15174 := by decide +kernel

private theorem ok_root_3_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.r T4_10.l T5_9.l suffix15174 = some suffix15182 := by decide +kernel

private theorem ok_root_3_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.r T4_10.l T5_9.r suffix15182 = some suffix15183 := by decide +kernel

private theorem ok_root_3_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.r T4_10.r T5_9.l suffix15183 = some suffix15187 := by decide +kernel

private theorem ok_root_3_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.r T4_10.r T5_9.r suffix15187 = some suffix15188 := by decide +kernel

private theorem ok_root_3_10_9_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l suffix15189 = some suffix15222 := by decide +kernel

private theorem ok_root_3_10_9_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r suffix15222 = some suffix15255 := by decide +kernel

private theorem ok_root_3_10_9_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l suffix15255 = some suffix15288 := by decide +kernel

private theorem ok_root_3_10_9_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r suffix15288 = some suffix15321 := by decide +kernel

private theorem ok_root_3_10_9_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l suffix15321 = some suffix15353 := by decide +kernel

private theorem ok_root_3_10_9_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r suffix15353 = some suffix15386 := by decide +kernel

private theorem ok_root_3_10_9_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l suffix15386 = some suffix15417 := by decide +kernel

private theorem ok_root_3_10_9_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r suffix15417 = some suffix15450 := by decide +kernel

private theorem ok_root_3_10_9_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l suffix15450 = some suffix15483 := by decide +kernel

private theorem ok_root_3_10_9_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r suffix15483 = some suffix15516 := by decide +kernel

private theorem ok_root_3_10_9_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l suffix15516 = some suffix15549 := by decide +kernel

private theorem ok_root_3_10_9_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r suffix15549 = some suffix15582 := by decide +kernel

private theorem ok_root_3_10_9_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l suffix15582 = some suffix15609 := by decide +kernel

private theorem ok_root_3_10_9_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r suffix15609 = some suffix15642 := by decide +kernel

private theorem ok_root_3_10_9_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l suffix15642 = some suffix15672 := by decide +kernel

private theorem ok_root_3_10_9_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r suffix15672 = some suffix15705 := by decide +kernel

private theorem ok_root_3_10_9_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l suffix15705 = some suffix15738 := by decide +kernel

private theorem ok_root_3_10_9_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r suffix15738 = some suffix15771 := by decide +kernel

private theorem ok_root_3_10_9_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l suffix15771 = some suffix15804 := by decide +kernel

private theorem ok_root_3_10_9_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r suffix15804 = some suffix15837 := by decide +kernel

private theorem ok_root_3_10_9_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l suffix15837 = some suffix15868 := by decide +kernel

private theorem ok_root_3_10_9_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r suffix15868 = some suffix15901 := by decide +kernel

private theorem ok_root_3_10_9_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l suffix15901 = some suffix15934 := by decide +kernel

private theorem ok_root_3_10_9_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r suffix15934 = some suffix15967 := by decide +kernel

private theorem ok_root_3_10_9_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l suffix15967 = some suffix16000 := by decide +kernel

private theorem ok_root_3_10_9_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r suffix16000 = some suffix16033 := by decide +kernel

private theorem ok_root_3_10_9_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l suffix16033 = some suffix16066 := by decide +kernel

private theorem ok_root_3_10_9_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r suffix16066 = some suffix16099 := by decide +kernel

private theorem ok_root_3_10_9_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l suffix16099 = some suffix16129 := by decide +kernel

private theorem ok_root_3_10_9_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r suffix16129 = some suffix16162 := by decide +kernel

private theorem ok_root_3_10_9_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l suffix16162 = some suffix16195 := by decide +kernel

private theorem ok_root_3_10_9_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r suffix16195 = some suffix16228 := by decide +kernel

private theorem ok_root_3_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.l T4_10.l T5_9.l suffix15188 = some suffix16228 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_3.l T4_10.l T5_9.l suffix15189 = some suffix16228
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15705)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15450)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15222)
            · exact ok_root_3_10_9_b24_b0
            · exact ok_root_3_10_9_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15288)
            · exact ok_root_3_10_9_b24_b2
            · exact ok_root_3_10_9_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15353)
            · exact ok_root_3_10_9_b24_b4
            · exact ok_root_3_10_9_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15417)
            · exact ok_root_3_10_9_b24_b6
            · exact ok_root_3_10_9_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15582)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15483)
            · exact ok_root_3_10_9_b24_b8
            · exact ok_root_3_10_9_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15549)
            · exact ok_root_3_10_9_b24_b10
            · exact ok_root_3_10_9_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15609)
            · exact ok_root_3_10_9_b24_b12
            · exact ok_root_3_10_9_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15672)
            · exact ok_root_3_10_9_b24_b14
            · exact ok_root_3_10_9_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15967)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15837)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15738)
            · exact ok_root_3_10_9_b24_b16
            · exact ok_root_3_10_9_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15804)
            · exact ok_root_3_10_9_b24_b18
            · exact ok_root_3_10_9_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15868)
            · exact ok_root_3_10_9_b24_b20
            · exact ok_root_3_10_9_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15934)
            · exact ok_root_3_10_9_b24_b22
            · exact ok_root_3_10_9_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16000)
            · exact ok_root_3_10_9_b24_b24
            · exact ok_root_3_10_9_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16066)
            · exact ok_root_3_10_9_b24_b26
            · exact ok_root_3_10_9_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16129)
            · exact ok_root_3_10_9_b24_b28
            · exact ok_root_3_10_9_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16195)
            · exact ok_root_3_10_9_b24_b30
            · exact ok_root_3_10_9_b24_b31

private theorem ok_root_3_10_9_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.r.l suffix16229 = some suffix16262 := by decide +kernel

private theorem ok_root_3_10_9_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.r.r suffix16262 = some suffix16263 := by decide +kernel

private theorem ok_root_3_10_9_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.r.l suffix16263 = some suffix16296 := by decide +kernel

private theorem ok_root_3_10_9_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.r.r suffix16296 = some suffix16297 := by decide +kernel

private theorem ok_root_3_10_9_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.r.l suffix16297 = some suffix16326 := by decide +kernel

private theorem ok_root_3_10_9_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.r.r suffix16326 = some suffix16327 := by decide +kernel

private theorem ok_root_3_10_9_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.r.l suffix16327 = some suffix16358 := by decide +kernel

private theorem ok_root_3_10_9_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.r.r suffix16358 = some suffix16359 := by decide +kernel

private theorem ok_root_3_10_9_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.r.l suffix16359 = some suffix16392 := by decide +kernel

private theorem ok_root_3_10_9_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.r.r suffix16392 = some suffix16393 := by decide +kernel

private theorem ok_root_3_10_9_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.r.l suffix16393 = some suffix16426 := by decide +kernel

private theorem ok_root_3_10_9_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.r.r suffix16426 = some suffix16458 := by decide +kernel

private theorem ok_root_3_10_9_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.r.l suffix16458 = some suffix16491 := by decide +kernel

private theorem ok_root_3_10_9_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.r.r suffix16491 = some suffix16492 := by decide +kernel

private theorem ok_root_3_10_9_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.r.l suffix16492 = some suffix16525 := by decide +kernel

private theorem ok_root_3_10_9_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.r.r suffix16525 = some suffix16555 := by decide +kernel

private theorem ok_root_3_10_9_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.r.l suffix16555 = some suffix16586 := by decide +kernel

private theorem ok_root_3_10_9_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.r.r suffix16586 = some suffix16587 := by decide +kernel

private theorem ok_root_3_10_9_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.r.l suffix16587 = some suffix16620 := by decide +kernel

private theorem ok_root_3_10_9_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.r.r suffix16620 = some suffix16621 := by decide +kernel

private theorem ok_root_3_10_9_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.r.l suffix16621 = some suffix16647 := by decide +kernel

private theorem ok_root_3_10_9_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.r.r suffix16647 = some suffix16648 := by decide +kernel

private theorem ok_root_3_10_9_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.r.l suffix16648 = some suffix16681 := by decide +kernel

private theorem ok_root_3_10_9_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.r.r suffix16681 = some suffix16682 := by decide +kernel

private theorem ok_root_3_10_9_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.r.l suffix16682 = some suffix16715 := by decide +kernel

private theorem ok_root_3_10_9_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.r.r suffix16715 = some suffix16716 := by decide +kernel

private theorem ok_root_3_10_9_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.r.l suffix16716 = some suffix16749 := by decide +kernel

private theorem ok_root_3_10_9_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.r.r suffix16749 = some suffix16781 := by decide +kernel

private theorem ok_root_3_10_9_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.r.l suffix16781 = some suffix16814 := by decide +kernel

private theorem ok_root_3_10_9_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.r.r suffix16814 = some suffix16815 := by decide +kernel

private theorem ok_root_3_10_9_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.r.l suffix16815 = some suffix16848 := by decide +kernel

private theorem ok_root_3_10_9_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.r.r suffix16848 = some suffix16881 := by decide +kernel

private theorem ok_root_3_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.l T4_10.l T5_9.r suffix16228 = some suffix16881 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_3.l T4_10.l T5_9.r suffix16229 = some suffix16881
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16555)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16359)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16262)
            · exact ok_root_3_10_9_b25_b0
            · exact ok_root_3_10_9_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16296)
            · exact ok_root_3_10_9_b25_b2
            · exact ok_root_3_10_9_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16326)
            · exact ok_root_3_10_9_b25_b4
            · exact ok_root_3_10_9_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16358)
            · exact ok_root_3_10_9_b25_b6
            · exact ok_root_3_10_9_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16458)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16392)
            · exact ok_root_3_10_9_b25_b8
            · exact ok_root_3_10_9_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16426)
            · exact ok_root_3_10_9_b25_b10
            · exact ok_root_3_10_9_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16491)
            · exact ok_root_3_10_9_b25_b12
            · exact ok_root_3_10_9_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16525)
            · exact ok_root_3_10_9_b25_b14
            · exact ok_root_3_10_9_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16682)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16586)
            · exact ok_root_3_10_9_b25_b16
            · exact ok_root_3_10_9_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16620)
            · exact ok_root_3_10_9_b25_b18
            · exact ok_root_3_10_9_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16647)
            · exact ok_root_3_10_9_b25_b20
            · exact ok_root_3_10_9_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16681)
            · exact ok_root_3_10_9_b25_b22
            · exact ok_root_3_10_9_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16781)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16715)
            · exact ok_root_3_10_9_b25_b24
            · exact ok_root_3_10_9_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16749)
            · exact ok_root_3_10_9_b25_b26
            · exact ok_root_3_10_9_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16814)
            · exact ok_root_3_10_9_b25_b28
            · exact ok_root_3_10_9_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16848)
            · exact ok_root_3_10_9_b25_b30
            · exact ok_root_3_10_9_b25_b31

private theorem ok_root_3_10_9_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.l suffix16882 = some suffix16914 := by decide +kernel

private theorem ok_root_3_10_9_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.r suffix16914 = some suffix16947 := by decide +kernel

private theorem ok_root_3_10_9_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.l suffix16947 = some suffix16948 := by decide +kernel

private theorem ok_root_3_10_9_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.r suffix16948 = some suffix16949 := by decide +kernel

private theorem ok_root_3_10_9_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.l suffix16949 = some suffix16960 := by decide +kernel

private theorem ok_root_3_10_9_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.r suffix16960 = some suffix16989 := by decide +kernel

private theorem ok_root_3_10_9_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.l suffix16989 = some suffix16990 := by decide +kernel

private theorem ok_root_3_10_9_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.r suffix16990 = some suffix16991 := by decide +kernel

private theorem ok_root_3_10_9_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.l suffix16991 = some suffix17021 := by decide +kernel

private theorem ok_root_3_10_9_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.r suffix17021 = some suffix17054 := by decide +kernel

private theorem ok_root_3_10_9_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.l suffix17054 = some suffix17055 := by decide +kernel

private theorem ok_root_3_10_9_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.r suffix17055 = some suffix17056 := by decide +kernel

private theorem ok_root_3_10_9_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.l suffix17056 = some suffix17072 := by decide +kernel

private theorem ok_root_3_10_9_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.r suffix17072 = some suffix17103 := by decide +kernel

private theorem ok_root_3_10_9_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.l suffix17103 = some suffix17104 := by decide +kernel

private theorem ok_root_3_10_9_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.r suffix17104 = some suffix17105 := by decide +kernel

private theorem ok_root_3_10_9_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.l suffix17105 = some suffix17138 := by decide +kernel

private theorem ok_root_3_10_9_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.r suffix17138 = some suffix17171 := by decide +kernel

private theorem ok_root_3_10_9_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.l suffix17171 = some suffix17172 := by decide +kernel

private theorem ok_root_3_10_9_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.r suffix17172 = some suffix17173 := by decide +kernel

private theorem ok_root_3_10_9_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.l suffix17173 = some suffix17204 := by decide +kernel

private theorem ok_root_3_10_9_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.r suffix17204 = some suffix17237 := by decide +kernel

private theorem ok_root_3_10_9_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.l suffix17237 = some suffix17238 := by decide +kernel

private theorem ok_root_3_10_9_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.r suffix17238 = some suffix17262 := by decide +kernel

private theorem ok_root_3_10_9_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.l suffix17262 = some suffix17295 := by decide +kernel

private theorem ok_root_3_10_9_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.r suffix17295 = some suffix17328 := by decide +kernel

private theorem ok_root_3_10_9_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.l suffix17328 = some suffix17329 := by decide +kernel

private theorem ok_root_3_10_9_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.r suffix17329 = some suffix17359 := by decide +kernel

private theorem ok_root_3_10_9_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.l suffix17359 = some suffix17391 := by decide +kernel

private theorem ok_root_3_10_9_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.r suffix17391 = some suffix17424 := by decide +kernel

private theorem ok_root_3_10_9_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.l suffix17424 = some suffix17425 := by decide +kernel

private theorem ok_root_3_10_9_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.r suffix17425 = some suffix17453 := by decide +kernel

private theorem ok_root_3_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.l T4_10.r T5_9.l suffix16881 = some suffix17453 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_3.l T4_10.r T5_9.l suffix16882 = some suffix17453
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17105)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16991)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16949)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16914)
            · exact ok_root_3_10_9_b26_b0
            · exact ok_root_3_10_9_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16948)
            · exact ok_root_3_10_9_b26_b2
            · exact ok_root_3_10_9_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16960)
            · exact ok_root_3_10_9_b26_b4
            · exact ok_root_3_10_9_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16990)
            · exact ok_root_3_10_9_b26_b6
            · exact ok_root_3_10_9_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17056)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17021)
            · exact ok_root_3_10_9_b26_b8
            · exact ok_root_3_10_9_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17055)
            · exact ok_root_3_10_9_b26_b10
            · exact ok_root_3_10_9_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17072)
            · exact ok_root_3_10_9_b26_b12
            · exact ok_root_3_10_9_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17104)
            · exact ok_root_3_10_9_b26_b14
            · exact ok_root_3_10_9_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17262)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17173)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17138)
            · exact ok_root_3_10_9_b26_b16
            · exact ok_root_3_10_9_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17172)
            · exact ok_root_3_10_9_b26_b18
            · exact ok_root_3_10_9_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17204)
            · exact ok_root_3_10_9_b26_b20
            · exact ok_root_3_10_9_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17238)
            · exact ok_root_3_10_9_b26_b22
            · exact ok_root_3_10_9_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17359)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17295)
            · exact ok_root_3_10_9_b26_b24
            · exact ok_root_3_10_9_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17329)
            · exact ok_root_3_10_9_b26_b26
            · exact ok_root_3_10_9_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17391)
            · exact ok_root_3_10_9_b26_b28
            · exact ok_root_3_10_9_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17425)
            · exact ok_root_3_10_9_b26_b30
            · exact ok_root_3_10_9_b26_b31

private theorem ok_root_3_10_9_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.l suffix17454 = some suffix17455 := by decide +kernel

private theorem ok_root_3_10_9_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.r suffix17455 = some suffix17456 := by decide +kernel

private theorem ok_root_3_10_9_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.l suffix17456 = some suffix17457 := by decide +kernel

private theorem ok_root_3_10_9_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.r suffix17457 = some suffix17457 := by decide +kernel

private theorem ok_root_3_10_9_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.l suffix17457 = some suffix17458 := by decide +kernel

private theorem ok_root_3_10_9_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.r suffix17458 = some suffix17459 := by decide +kernel

private theorem ok_root_3_10_9_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.l suffix17459 = some suffix17460 := by decide +kernel

private theorem ok_root_3_10_9_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.r suffix17460 = some suffix17460 := by decide +kernel

private theorem ok_root_3_10_9_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.l suffix17460 = some suffix17493 := by decide +kernel

private theorem ok_root_3_10_9_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.r suffix17493 = some suffix17494 := by decide +kernel

private theorem ok_root_3_10_9_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.l suffix17494 = some suffix17495 := by decide +kernel

private theorem ok_root_3_10_9_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.r suffix17495 = some suffix17496 := by decide +kernel

private theorem ok_root_3_10_9_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.l suffix17496 = some suffix17527 := by decide +kernel

private theorem ok_root_3_10_9_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.r suffix17527 = some suffix17528 := by decide +kernel

private theorem ok_root_3_10_9_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.l suffix17528 = some suffix17529 := by decide +kernel

private theorem ok_root_3_10_9_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.r suffix17529 = some suffix17530 := by decide +kernel

private theorem ok_root_3_10_9_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.l suffix17530 = some suffix17563 := by decide +kernel

private theorem ok_root_3_10_9_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.r suffix17563 = some suffix17564 := by decide +kernel

private theorem ok_root_3_10_9_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.l suffix17564 = some suffix17565 := by decide +kernel

private theorem ok_root_3_10_9_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.r suffix17565 = some suffix17566 := by decide +kernel

private theorem ok_root_3_10_9_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.l suffix17566 = some suffix17598 := by decide +kernel

private theorem ok_root_3_10_9_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.r suffix17598 = some suffix17599 := by decide +kernel

private theorem ok_root_3_10_9_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.l suffix17599 = some suffix17600 := by decide +kernel

private theorem ok_root_3_10_9_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.r suffix17600 = some suffix17601 := by decide +kernel

private theorem ok_root_3_10_9_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.l suffix17601 = some suffix17634 := by decide +kernel

private theorem ok_root_3_10_9_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.r suffix17634 = some suffix17660 := by decide +kernel

private theorem ok_root_3_10_9_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.l suffix17660 = some suffix17685 := by decide +kernel

private theorem ok_root_3_10_9_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.r suffix17685 = some suffix17686 := by decide +kernel

private theorem ok_root_3_10_9_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.l suffix17686 = some suffix17719 := by decide +kernel

private theorem ok_root_3_10_9_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.r suffix17719 = some suffix17751 := by decide +kernel

private theorem ok_root_3_10_9_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.l suffix17751 = some suffix17778 := by decide +kernel

private theorem ok_root_3_10_9_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.r suffix17778 = some suffix17779 := by decide +kernel

private theorem ok_root_3_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.l T4_10.r T5_9.r suffix17453 = some suffix17779 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_3.l T4_10.r T5_9.r suffix17454 = some suffix17779
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17530)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17460)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17457)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17455)
            · exact ok_root_3_10_9_b27_b0
            · exact ok_root_3_10_9_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17457)
            · exact ok_root_3_10_9_b27_b2
            · exact ok_root_3_10_9_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17458)
            · exact ok_root_3_10_9_b27_b4
            · exact ok_root_3_10_9_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17460)
            · exact ok_root_3_10_9_b27_b6
            · exact ok_root_3_10_9_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17493)
            · exact ok_root_3_10_9_b27_b8
            · exact ok_root_3_10_9_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17495)
            · exact ok_root_3_10_9_b27_b10
            · exact ok_root_3_10_9_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17527)
            · exact ok_root_3_10_9_b27_b12
            · exact ok_root_3_10_9_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17529)
            · exact ok_root_3_10_9_b27_b14
            · exact ok_root_3_10_9_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17601)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17566)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17563)
            · exact ok_root_3_10_9_b27_b16
            · exact ok_root_3_10_9_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17565)
            · exact ok_root_3_10_9_b27_b18
            · exact ok_root_3_10_9_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17598)
            · exact ok_root_3_10_9_b27_b20
            · exact ok_root_3_10_9_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17600)
            · exact ok_root_3_10_9_b27_b22
            · exact ok_root_3_10_9_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17686)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17634)
            · exact ok_root_3_10_9_b27_b24
            · exact ok_root_3_10_9_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17685)
            · exact ok_root_3_10_9_b27_b26
            · exact ok_root_3_10_9_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17719)
            · exact ok_root_3_10_9_b27_b28
            · exact ok_root_3_10_9_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17778)
            · exact ok_root_3_10_9_b27_b30
            · exact ok_root_3_10_9_b27_b31

private theorem ok_root_3_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.r T4_10.l T5_9.l suffix17779 = some suffix17954 := by decide +kernel

private theorem ok_root_3_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.r T4_10.l T5_9.r suffix17954 = some suffix18106 := by decide +kernel

private theorem ok_root_3_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.r T4_10.r T5_9.l suffix18106 = some suffix18214 := by decide +kernel

private theorem ok_root_3_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.r T4_10.r T5_9.r suffix18214 = some suffix18311 := by decide +kernel

private theorem ok_root_3_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_3.v).add T4_10.v).add T5_9.v) T1_8 T2_1 T3_3 T4_10 T5_9 suffix13896 = some suffix18311 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_3 T4_10 T5_9 suffix13897 = some suffix18311
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14550)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14001)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13992)
            · exact ok_root_3_10_9_b0
            · exact ok_root_3_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13999)
            · exact ok_root_3_10_9_b2
            · exact ok_root_3_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14001)
            · exact ok_root_3_10_9_b4
            · exact ok_root_3_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14001)
            · exact ok_root_3_10_9_b6
            · exact ok_root_3_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14537)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14380)
            · exact ok_root_3_10_9_b8
            · exact ok_root_3_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14530)
            · exact ok_root_3_10_9_b10
            · exact ok_root_3_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14548)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14542)
            · exact ok_root_3_10_9_b12
            · exact ok_root_3_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14549)
            · exact ok_root_3_10_9_b14
            · exact ok_root_3_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15188)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15004)
            · exact ok_root_3_10_9_b16
            · exact ok_root_3_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15167)
            · exact ok_root_3_10_9_b18
            · exact ok_root_3_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15182)
            · exact ok_root_3_10_9_b20
            · exact ok_root_3_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15187)
            · exact ok_root_3_10_9_b22
            · exact ok_root_3_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16228)
            · exact ok_root_3_10_9_b24
            · exact ok_root_3_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17453)
            · exact ok_root_3_10_9_b26
            · exact ok_root_3_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17954)
            · exact ok_root_3_10_9_b28
            · exact ok_root_3_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18214)
            · exact ok_root_3_10_9_b30
            · exact ok_root_3_10_9_b31

private theorem ok_root_3_10_10 : run_root_3_10 T5_10 suffix18311 = some suffix18324 := by decide +kernel

private theorem ok_root_3_10_11 : run_root_3_10 T5_11 suffix18324 = some suffix18325 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix13499 = some suffix18325 := by
  have h12 : allH [] run_root_3_10 suffix18325 = some suffix18325 := rfl
  have h11 := prepend (f := run_root_3_10) ok_root_3_10_11 h12
  have h10 := prepend (f := run_root_3_10) ok_root_3_10_10 h11
  have h9 := prepend (f := run_root_3_10) ok_root_3_10_9 h10
  have h8 := prepend (f := run_root_3_10) ok_root_3_10_8 h9
  have h7 := prepend (f := run_root_3_10) ok_root_3_10_7 h8
  have h6 := prepend (f := run_root_3_10) ok_root_3_10_6 h7
  have h5 := prepend (f := run_root_3_10) ok_root_3_10_5 h6
  have h4 := prepend (f := run_root_3_10) ok_root_3_10_4 h5
  have h3 := prepend (f := run_root_3_10) ok_root_3_10_3 h4
  have h2 := prepend (f := run_root_3_10) ok_root_3_10_2 h3
  have h1 := prepend (f := run_root_3_10) ok_root_3_10_1 h2
  have h0 := prepend (f := run_root_3_10) ok_root_3_10_0 h1
  exact h0

private theorem ok_root_3_11 : run_root_3 T4_11 suffix18325 = some suffix18336 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix12990 = some suffix18336 := by
  have h12 : allH [] run_root_3 suffix18336 = some suffix18336 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix18336 = some suffix18387 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix18387 = some suffix18403 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix18403 = some suffix18422 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix18422 = some suffix18481 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix18481 = some suffix18494 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix18494 = some suffix18497 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix18497 = some suffix18500 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix18500 = some suffix18506 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_1.v) T1_8 T2_1 L3 L4 L5 suffix0 = some suffix18506 := by
  have h12 : allH [] run_root suffix18506 = some suffix18506 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_1 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_01

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_8_1 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_1 L3 L4 L5 hs_8_1 = true := by
  rw [Replay08_01.original]
  exact Replay08_01.checked
#print axioms sub2_8_1
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_8_1 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
