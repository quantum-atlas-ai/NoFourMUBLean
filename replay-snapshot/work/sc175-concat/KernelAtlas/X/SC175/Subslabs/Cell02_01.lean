import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell02_01
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_1.v).add v.v) T1_2 T2_1 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix19 = some suffix78 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix78 = some suffix91 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix91 = some suffix94 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix94 = some suffix97 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix97 = some suffix103 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix103 = some suffix161 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_1.v).add T3_7.v).add v.v) T1_2 T2_1 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix161 = some suffix162 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix162 = some suffix164 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix164 = some suffix168 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix168 = some suffix422 := by decide +kernel

private noncomputable def run_root_7_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_7.v).add T4_4.v).add v.v) T1_2 T2_1 T3_7 T4_4 v

private theorem ok_root_7_4_0 : run_root_7_4 T5_0 suffix422 = some suffix422 := by decide +kernel

private theorem ok_root_7_4_1 : run_root_7_4 T5_1 suffix422 = some suffix422 := by decide +kernel

private theorem ok_root_7_4_2 : run_root_7_4 T5_2 suffix422 = some suffix422 := by decide +kernel

private theorem ok_root_7_4_3 : run_root_7_4 T5_3 suffix422 = some suffix423 := by decide +kernel

private theorem ok_root_7_4_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_1.l T3_7.l T4_4.l T5_4.l suffix424 = some suffix425 := by decide +kernel

private theorem ok_root_7_4_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_1.l T3_7.l T4_4.l T5_4.r suffix425 = some suffix428 := by decide +kernel

private theorem ok_root_7_4_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_1.l T3_7.l T4_4.r T5_4.l suffix428 = some suffix428 := by decide +kernel

private theorem ok_root_7_4_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_1.l T3_7.l T4_4.r T5_4.r suffix428 = some suffix428 := by decide +kernel

private theorem ok_root_7_4_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_1.l T3_7.r T4_4.l T5_4.l suffix428 = some suffix428 := by decide +kernel

private theorem ok_root_7_4_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_1.l T3_7.r T4_4.l T5_4.r suffix428 = some suffix429 := by decide +kernel

private theorem ok_root_7_4_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_1.l T3_7.r T4_4.r T5_4.l suffix429 = some suffix429 := by decide +kernel

private theorem ok_root_7_4_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_1.l T3_7.r T4_4.r T5_4.r suffix429 = some suffix429 := by decide +kernel

private theorem ok_root_7_4_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_1.r T3_7.l T4_4.l T5_4.l suffix429 = some suffix437 := by decide +kernel

private theorem ok_root_7_4_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_1.r T3_7.l T4_4.l T5_4.r suffix437 = some suffix562 := by decide +kernel

private theorem ok_root_7_4_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_1.r T3_7.l T4_4.r T5_4.l suffix562 = some suffix562 := by decide +kernel

private theorem ok_root_7_4_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_1.r T3_7.l T4_4.r T5_4.r suffix562 = some suffix565 := by decide +kernel

private theorem ok_root_7_4_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_1.r T3_7.r T4_4.l T5_4.l suffix565 = some suffix566 := by decide +kernel

private theorem ok_root_7_4_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_1.r T3_7.r T4_4.l T5_4.r suffix566 = some suffix619 := by decide +kernel

private theorem ok_root_7_4_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_1.r T3_7.r T4_4.r T5_4.l suffix619 = some suffix619 := by decide +kernel

private theorem ok_root_7_4_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_1.r T3_7.r T4_4.r T5_4.r suffix619 = some suffix621 := by decide +kernel

private theorem ok_root_7_4_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_1.l T3_7.l T4_4.l T5_4.l suffix621 = some suffix621 := by decide +kernel

private theorem ok_root_7_4_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_1.l T3_7.l T4_4.l T5_4.r suffix621 = some suffix625 := by decide +kernel

private theorem ok_root_7_4_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_1.l T3_7.l T4_4.r T5_4.l suffix625 = some suffix625 := by decide +kernel

private theorem ok_root_7_4_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_1.l T3_7.l T4_4.r T5_4.r suffix625 = some suffix626 := by decide +kernel

private theorem ok_root_7_4_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_1.l T3_7.r T4_4.l T5_4.l suffix626 = some suffix626 := by decide +kernel

private theorem ok_root_7_4_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_1.l T3_7.r T4_4.l T5_4.r suffix626 = some suffix627 := by decide +kernel

private theorem ok_root_7_4_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_1.l T3_7.r T4_4.r T5_4.l suffix627 = some suffix627 := by decide +kernel

private theorem ok_root_7_4_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_1.l T3_7.r T4_4.r T5_4.r suffix627 = some suffix627 := by decide +kernel

private theorem ok_root_7_4_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_1.r T3_7.l T4_4.l T5_4.l suffix627 = some suffix635 := by decide +kernel

private theorem ok_root_7_4_4_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.l T5_4.r.l suffix636 = some suffix637 := by decide +kernel

private theorem ok_root_7_4_4_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.l T5_4.r.r suffix637 = some suffix638 := by decide +kernel

private theorem ok_root_7_4_4_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.r T5_4.r.l suffix638 = some suffix639 := by decide +kernel

private theorem ok_root_7_4_4_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.r T5_4.r.r suffix639 = some suffix640 := by decide +kernel

private theorem ok_root_7_4_4_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.l T5_4.r.l suffix640 = some suffix641 := by decide +kernel

private theorem ok_root_7_4_4_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.l T5_4.r.r suffix641 = some suffix670 := by decide +kernel

private theorem ok_root_7_4_4_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.r T5_4.r.l suffix670 = some suffix671 := by decide +kernel

private theorem ok_root_7_4_4_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.r T5_4.r.r suffix671 = some suffix688 := by decide +kernel

private theorem ok_root_7_4_4_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.l T5_4.r.l suffix688 = some suffix689 := by decide +kernel

private theorem ok_root_7_4_4_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.l T5_4.r.r suffix689 = some suffix690 := by decide +kernel

private theorem ok_root_7_4_4_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.r T5_4.r.l suffix690 = some suffix691 := by decide +kernel

private theorem ok_root_7_4_4_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.r T5_4.r.r suffix691 = some suffix692 := by decide +kernel

private theorem ok_root_7_4_4_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.l T5_4.r.l suffix692 = some suffix723 := by decide +kernel

private theorem ok_root_7_4_4_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.l T5_4.r.r suffix723 = some suffix756 := by decide +kernel

private theorem ok_root_7_4_4_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.r T5_4.r.l suffix756 = some suffix778 := by decide +kernel

private theorem ok_root_7_4_4_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.r T5_4.r.r suffix778 = some suffix811 := by decide +kernel

private theorem ok_root_7_4_4_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.l T5_4.r.l suffix811 = some suffix812 := by decide +kernel

private theorem ok_root_7_4_4_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.l T5_4.r.r suffix812 = some suffix813 := by decide +kernel

private theorem ok_root_7_4_4_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.r T5_4.r.l suffix813 = some suffix814 := by decide +kernel

private theorem ok_root_7_4_4_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.r T5_4.r.r suffix814 = some suffix815 := by decide +kernel

private theorem ok_root_7_4_4_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.l T5_4.r.l suffix815 = some suffix816 := by decide +kernel

private theorem ok_root_7_4_4_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.l T5_4.r.r suffix816 = some suffix817 := by decide +kernel

private theorem ok_root_7_4_4_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.r T5_4.r.l suffix817 = some suffix818 := by decide +kernel

private theorem ok_root_7_4_4_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.r T5_4.r.r suffix818 = some suffix831 := by decide +kernel

private theorem ok_root_7_4_4_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.l T5_4.r.l suffix831 = some suffix832 := by decide +kernel

private theorem ok_root_7_4_4_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.l T5_4.r.r suffix832 = some suffix833 := by decide +kernel

private theorem ok_root_7_4_4_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.r T5_4.r.l suffix833 = some suffix834 := by decide +kernel

private theorem ok_root_7_4_4_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.r T5_4.r.r suffix834 = some suffix835 := by decide +kernel

private theorem ok_root_7_4_4_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.l T5_4.r.l suffix835 = some suffix849 := by decide +kernel

private theorem ok_root_7_4_4_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.l T5_4.r.r suffix849 = some suffix881 := by decide +kernel

private theorem ok_root_7_4_4_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.r T5_4.r.l suffix881 = some suffix896 := by decide +kernel

private theorem ok_root_7_4_4_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.r T5_4.r.r suffix896 = some suffix929 := by decide +kernel

private theorem ok_root_7_4_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_1.r T3_7.l T4_4.l T5_4.r suffix635 = some suffix929 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_7.l T4_4.l T5_4.r suffix636 = some suffix929
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix688)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix637)
            · exact ok_root_7_4_4_b25_b0
            · exact ok_root_7_4_4_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
            · exact ok_root_7_4_4_b25_b2
            · exact ok_root_7_4_4_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix641)
            · exact ok_root_7_4_4_b25_b4
            · exact ok_root_7_4_4_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix671)
            · exact ok_root_7_4_4_b25_b6
            · exact ok_root_7_4_4_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix689)
            · exact ok_root_7_4_4_b25_b8
            · exact ok_root_7_4_4_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
            · exact ok_root_7_4_4_b25_b10
            · exact ok_root_7_4_4_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix723)
            · exact ok_root_7_4_4_b25_b12
            · exact ok_root_7_4_4_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
            · exact ok_root_7_4_4_b25_b14
            · exact ok_root_7_4_4_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix831)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_7_4_4_b25_b16
            · exact ok_root_7_4_4_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
            · exact ok_root_7_4_4_b25_b18
            · exact ok_root_7_4_4_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
            · exact ok_root_7_4_4_b25_b20
            · exact ok_root_7_4_4_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
            · exact ok_root_7_4_4_b25_b22
            · exact ok_root_7_4_4_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix832)
            · exact ok_root_7_4_4_b25_b24
            · exact ok_root_7_4_4_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix834)
            · exact ok_root_7_4_4_b25_b26
            · exact ok_root_7_4_4_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix849)
            · exact ok_root_7_4_4_b25_b28
            · exact ok_root_7_4_4_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
            · exact ok_root_7_4_4_b25_b30
            · exact ok_root_7_4_4_b25_b31

private theorem ok_root_7_4_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_1.r T3_7.l T4_4.r T5_4.l suffix929 = some suffix930 := by decide +kernel

private theorem ok_root_7_4_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_1.r T3_7.l T4_4.r T5_4.r suffix930 = some suffix990 := by decide +kernel

private theorem ok_root_7_4_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_1.r T3_7.r T4_4.l T5_4.l suffix990 = some suffix991 := by decide +kernel

private theorem ok_root_7_4_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_1.r T3_7.r T4_4.l T5_4.r suffix991 = some suffix1158 := by decide +kernel

private theorem ok_root_7_4_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_1.r T3_7.r T4_4.r T5_4.l suffix1158 = some suffix1158 := by decide +kernel

private theorem ok_root_7_4_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_1.r T3_7.r T4_4.r T5_4.r suffix1158 = some suffix1195 := by decide +kernel

private theorem ok_root_7_4_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_7.v).add T4_4.v).add T5_4.v) T1_2 T2_1 T3_7 T4_4 T5_4 suffix423 = some suffix1195 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_7 T4_4 T5_4 suffix424 = some suffix1195
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix621)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix428)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix425)
            · exact ok_root_7_4_4_b0
            · exact ok_root_7_4_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix428)
            · exact ok_root_7_4_4_b2
            · exact ok_root_7_4_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix428)
            · exact ok_root_7_4_4_b4
            · exact ok_root_7_4_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
            · exact ok_root_7_4_4_b6
            · exact ok_root_7_4_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix565)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
            · exact ok_root_7_4_4_b8
            · exact ok_root_7_4_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix562)
            · exact ok_root_7_4_4_b10
            · exact ok_root_7_4_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix566)
            · exact ok_root_7_4_4_b12
            · exact ok_root_7_4_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_7_4_4_b14
            · exact ok_root_7_4_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix621)
            · exact ok_root_7_4_4_b16
            · exact ok_root_7_4_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
            · exact ok_root_7_4_4_b18
            · exact ok_root_7_4_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
            · exact ok_root_7_4_4_b20
            · exact ok_root_7_4_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_7_4_4_b22
            · exact ok_root_7_4_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
            · exact ok_root_7_4_4_b24
            · exact ok_root_7_4_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
            · exact ok_root_7_4_4_b26
            · exact ok_root_7_4_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
            · exact ok_root_7_4_4_b28
            · exact ok_root_7_4_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1158)
            · exact ok_root_7_4_4_b30
            · exact ok_root_7_4_4_b31

private theorem ok_root_7_4_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_1.l T3_7.l T4_4.l T5_5.l suffix1196 = some suffix1200 := by decide +kernel

private theorem ok_root_7_4_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_1.l T3_7.l T4_4.l T5_5.r suffix1200 = some suffix1201 := by decide +kernel

private theorem ok_root_7_4_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_1.l T3_7.l T4_4.r T5_5.l suffix1201 = some suffix1201 := by decide +kernel

private theorem ok_root_7_4_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_1.l T3_7.l T4_4.r T5_5.r suffix1201 = some suffix1201 := by decide +kernel

private theorem ok_root_7_4_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_1.l T3_7.r T4_4.l T5_5.l suffix1201 = some suffix1203 := by decide +kernel

private theorem ok_root_7_4_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_1.l T3_7.r T4_4.l T5_5.r suffix1203 = some suffix1204 := by decide +kernel

private theorem ok_root_7_4_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_1.l T3_7.r T4_4.r T5_5.l suffix1204 = some suffix1204 := by decide +kernel

private theorem ok_root_7_4_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_1.l T3_7.r T4_4.r T5_5.r suffix1204 = some suffix1204 := by decide +kernel

private theorem ok_root_7_4_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_1.r T3_7.l T4_4.l T5_5.l suffix1204 = some suffix1325 := by decide +kernel

private theorem ok_root_7_4_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_1.r T3_7.l T4_4.l T5_5.r suffix1325 = some suffix1329 := by decide +kernel

private theorem ok_root_7_4_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_1.r T3_7.l T4_4.r T5_5.l suffix1329 = some suffix1333 := by decide +kernel

private theorem ok_root_7_4_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_1.r T3_7.l T4_4.r T5_5.r suffix1333 = some suffix1333 := by decide +kernel

private theorem ok_root_7_4_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_1.r T3_7.r T4_4.l T5_5.l suffix1333 = some suffix1442 := by decide +kernel

private theorem ok_root_7_4_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_1.r T3_7.r T4_4.l T5_5.r suffix1442 = some suffix1448 := by decide +kernel

private theorem ok_root_7_4_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_1.r T3_7.r T4_4.r T5_5.l suffix1448 = some suffix1451 := by decide +kernel

private theorem ok_root_7_4_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_1.r T3_7.r T4_4.r T5_5.r suffix1451 = some suffix1452 := by decide +kernel

private theorem ok_root_7_4_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_1.l T3_7.l T4_4.l T5_5.l suffix1452 = some suffix1453 := by decide +kernel

private theorem ok_root_7_4_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_1.l T3_7.l T4_4.l T5_5.r suffix1453 = some suffix1454 := by decide +kernel

private theorem ok_root_7_4_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_1.l T3_7.l T4_4.r T5_5.l suffix1454 = some suffix1455 := by decide +kernel

private theorem ok_root_7_4_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_1.l T3_7.l T4_4.r T5_5.r suffix1455 = some suffix1456 := by decide +kernel

private theorem ok_root_7_4_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_1.l T3_7.r T4_4.l T5_5.l suffix1456 = some suffix1461 := by decide +kernel

private theorem ok_root_7_4_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_1.l T3_7.r T4_4.l T5_5.r suffix1461 = some suffix1462 := by decide +kernel

private theorem ok_root_7_4_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_1.l T3_7.r T4_4.r T5_5.l suffix1462 = some suffix1463 := by decide +kernel

private theorem ok_root_7_4_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_1.l T3_7.r T4_4.r T5_5.r suffix1463 = some suffix1464 := by decide +kernel

private theorem ok_root_7_4_5_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.l T5_5.l.l suffix1465 = some suffix1466 := by decide +kernel

private theorem ok_root_7_4_5_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.l T5_5.l.r suffix1466 = some suffix1467 := by decide +kernel

private theorem ok_root_7_4_5_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.r T5_5.l.l suffix1467 = some suffix1468 := by decide +kernel

private theorem ok_root_7_4_5_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.r T5_5.l.r suffix1468 = some suffix1469 := by decide +kernel

private theorem ok_root_7_4_5_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.l T5_5.l.l suffix1469 = some suffix1470 := by decide +kernel

private theorem ok_root_7_4_5_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.l T5_5.l.r suffix1470 = some suffix1471 := by decide +kernel

private theorem ok_root_7_4_5_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.r T5_5.l.l suffix1471 = some suffix1498 := by decide +kernel

private theorem ok_root_7_4_5_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.r T5_5.l.r suffix1498 = some suffix1520 := by decide +kernel

private theorem ok_root_7_4_5_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.l T5_5.l.l suffix1520 = some suffix1521 := by decide +kernel

private theorem ok_root_7_4_5_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.l T5_5.l.r suffix1521 = some suffix1522 := by decide +kernel

private theorem ok_root_7_4_5_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.r T5_5.l.l suffix1522 = some suffix1523 := by decide +kernel

private theorem ok_root_7_4_5_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.r T5_5.l.r suffix1523 = some suffix1524 := by decide +kernel

private theorem ok_root_7_4_5_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.l T5_5.l.l suffix1524 = some suffix1557 := by decide +kernel

private theorem ok_root_7_4_5_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.l T5_5.l.r suffix1557 = some suffix1590 := by decide +kernel

private theorem ok_root_7_4_5_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.r T5_5.l.l suffix1590 = some suffix1623 := by decide +kernel

private theorem ok_root_7_4_5_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.r T5_5.l.r suffix1623 = some suffix1656 := by decide +kernel

private theorem ok_root_7_4_5_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.l T5_5.l.l suffix1656 = some suffix1657 := by decide +kernel

private theorem ok_root_7_4_5_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.l T5_5.l.r suffix1657 = some suffix1658 := by decide +kernel

private theorem ok_root_7_4_5_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.r T5_5.l.l suffix1658 = some suffix1659 := by decide +kernel

private theorem ok_root_7_4_5_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.r T5_5.l.r suffix1659 = some suffix1660 := by decide +kernel

private theorem ok_root_7_4_5_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.l T5_5.l.l suffix1660 = some suffix1661 := by decide +kernel

private theorem ok_root_7_4_5_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.l T5_5.l.r suffix1661 = some suffix1684 := by decide +kernel

private theorem ok_root_7_4_5_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.r T5_5.l.l suffix1684 = some suffix1714 := by decide +kernel

private theorem ok_root_7_4_5_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.r T5_5.l.r suffix1714 = some suffix1715 := by decide +kernel

private theorem ok_root_7_4_5_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.l T5_5.l.l suffix1715 = some suffix1716 := by decide +kernel

private theorem ok_root_7_4_5_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.l T5_5.l.r suffix1716 = some suffix1717 := by decide +kernel

private theorem ok_root_7_4_5_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.r T5_5.l.l suffix1717 = some suffix1718 := by decide +kernel

private theorem ok_root_7_4_5_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.r T5_5.l.r suffix1718 = some suffix1719 := by decide +kernel

private theorem ok_root_7_4_5_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.l T5_5.l.l suffix1719 = some suffix1752 := by decide +kernel

private theorem ok_root_7_4_5_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.l T5_5.l.r suffix1752 = some suffix1784 := by decide +kernel

private theorem ok_root_7_4_5_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.r T5_5.l.l suffix1784 = some suffix1817 := by decide +kernel

private theorem ok_root_7_4_5_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.r T5_5.l.r suffix1817 = some suffix1850 := by decide +kernel

private theorem ok_root_7_4_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_1.r T3_7.l T4_4.l T5_5.l suffix1464 = some suffix1850 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_7.l T4_4.l T5_5.l suffix1465 = some suffix1850
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1466)
            · exact ok_root_7_4_5_b24_b0
            · exact ok_root_7_4_5_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1468)
            · exact ok_root_7_4_5_b24_b2
            · exact ok_root_7_4_5_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1470)
            · exact ok_root_7_4_5_b24_b4
            · exact ok_root_7_4_5_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1498)
            · exact ok_root_7_4_5_b24_b6
            · exact ok_root_7_4_5_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1524)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1521)
            · exact ok_root_7_4_5_b24_b8
            · exact ok_root_7_4_5_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1523)
            · exact ok_root_7_4_5_b24_b10
            · exact ok_root_7_4_5_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1557)
            · exact ok_root_7_4_5_b24_b12
            · exact ok_root_7_4_5_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
            · exact ok_root_7_4_5_b24_b14
            · exact ok_root_7_4_5_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1715)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1657)
            · exact ok_root_7_4_5_b24_b16
            · exact ok_root_7_4_5_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
            · exact ok_root_7_4_5_b24_b18
            · exact ok_root_7_4_5_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_7_4_5_b24_b20
            · exact ok_root_7_4_5_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
            · exact ok_root_7_4_5_b24_b22
            · exact ok_root_7_4_5_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
            · exact ok_root_7_4_5_b24_b24
            · exact ok_root_7_4_5_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1718)
            · exact ok_root_7_4_5_b24_b26
            · exact ok_root_7_4_5_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1752)
            · exact ok_root_7_4_5_b24_b28
            · exact ok_root_7_4_5_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1817)
            · exact ok_root_7_4_5_b24_b30
            · exact ok_root_7_4_5_b24_b31

private theorem ok_root_7_4_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_1.r T3_7.l T4_4.l T5_5.r suffix1850 = some suffix1942 := by decide +kernel

private theorem ok_root_7_4_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_1.r T3_7.l T4_4.r T5_5.l suffix1942 = some suffix2099 := by decide +kernel

private theorem ok_root_7_4_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_1.r T3_7.l T4_4.r T5_5.r suffix2099 = some suffix2133 := by decide +kernel

private theorem ok_root_7_4_5_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.r.l T4_4.l.l T5_5.l.l suffix2134 = some suffix2159 := by decide +kernel

private theorem ok_root_7_4_5_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.r.l T4_4.l.l T5_5.l.r suffix2159 = some suffix2160 := by decide +kernel

private theorem ok_root_7_4_5_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.r.l T4_4.l.r T5_5.l.l suffix2160 = some suffix2175 := by decide +kernel

private theorem ok_root_7_4_5_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.r.l T4_4.l.r T5_5.l.r suffix2175 = some suffix2191 := by decide +kernel

private theorem ok_root_7_4_5_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.r.r T4_4.l.l T5_5.l.l suffix2191 = some suffix2192 := by decide +kernel

private theorem ok_root_7_4_5_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.r.r T4_4.l.l T5_5.l.r suffix2192 = some suffix2193 := by decide +kernel

private theorem ok_root_7_4_5_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.r.r T4_4.l.r T5_5.l.l suffix2193 = some suffix2194 := by decide +kernel

private theorem ok_root_7_4_5_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.r.r T4_4.l.r T5_5.l.r suffix2194 = some suffix2195 := by decide +kernel

private theorem ok_root_7_4_5_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.r.l T4_4.l.l T5_5.l.l suffix2195 = some suffix2228 := by decide +kernel

private theorem ok_root_7_4_5_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.r.l T4_4.l.l T5_5.l.r suffix2228 = some suffix2261 := by decide +kernel

private theorem ok_root_7_4_5_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.r.l T4_4.l.r T5_5.l.l suffix2261 = some suffix2294 := by decide +kernel

private theorem ok_root_7_4_5_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.r.l T4_4.l.r T5_5.l.r suffix2294 = some suffix2327 := by decide +kernel

private theorem ok_root_7_4_5_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.r.r T4_4.l.l T5_5.l.l suffix2327 = some suffix2348 := by decide +kernel

private theorem ok_root_7_4_5_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.r.r T4_4.l.l T5_5.l.r suffix2348 = some suffix2369 := by decide +kernel

private theorem ok_root_7_4_5_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.r.r T4_4.l.r T5_5.l.l suffix2369 = some suffix2393 := by decide +kernel

private theorem ok_root_7_4_5_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.r.r T4_4.l.r T5_5.l.r suffix2393 = some suffix2419 := by decide +kernel

private theorem ok_root_7_4_5_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.r.l T4_4.l.l T5_5.l.l suffix2419 = some suffix2420 := by decide +kernel

private theorem ok_root_7_4_5_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.r.l T4_4.l.l T5_5.l.r suffix2420 = some suffix2421 := by decide +kernel

private theorem ok_root_7_4_5_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.r.l T4_4.l.r T5_5.l.l suffix2421 = some suffix2442 := by decide +kernel

private theorem ok_root_7_4_5_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.r.l T4_4.l.r T5_5.l.r suffix2442 = some suffix2443 := by decide +kernel

private theorem ok_root_7_4_5_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.r.r T4_4.l.l T5_5.l.l suffix2443 = some suffix2444 := by decide +kernel

private theorem ok_root_7_4_5_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.r.r T4_4.l.l T5_5.l.r suffix2444 = some suffix2445 := by decide +kernel

private theorem ok_root_7_4_5_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.r.r T4_4.l.r T5_5.l.l suffix2445 = some suffix2446 := by decide +kernel

private theorem ok_root_7_4_5_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.r.r T4_4.l.r T5_5.l.r suffix2446 = some suffix2447 := by decide +kernel

private theorem ok_root_7_4_5_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.r.l T4_4.l.l T5_5.l.l suffix2447 = some suffix2478 := by decide +kernel

private theorem ok_root_7_4_5_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.r.l T4_4.l.l T5_5.l.r suffix2478 = some suffix2511 := by decide +kernel

private theorem ok_root_7_4_5_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.r.l T4_4.l.r T5_5.l.l suffix2511 = some suffix2544 := by decide +kernel

private theorem ok_root_7_4_5_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.r.l T4_4.l.r T5_5.l.r suffix2544 = some suffix2577 := by decide +kernel

private theorem ok_root_7_4_5_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.r.r T4_4.l.l T5_5.l.l suffix2577 = some suffix2578 := by decide +kernel

private theorem ok_root_7_4_5_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.r.r T4_4.l.l T5_5.l.r suffix2578 = some suffix2579 := by decide +kernel

private theorem ok_root_7_4_5_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.r.r T4_4.l.r T5_5.l.l suffix2579 = some suffix2605 := by decide +kernel

private theorem ok_root_7_4_5_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.r.r T4_4.l.r T5_5.l.r suffix2605 = some suffix2638 := by decide +kernel

private theorem ok_root_7_4_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_1.r T3_7.r T4_4.l T5_5.l suffix2133 = some suffix2638 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_7.r T4_4.l T5_5.l suffix2134 = some suffix2638
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2419)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2195)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
            · exact ok_root_7_4_5_b28_b0
            · exact ok_root_7_4_5_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
            · exact ok_root_7_4_5_b28_b2
            · exact ok_root_7_4_5_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
            · exact ok_root_7_4_5_b28_b4
            · exact ok_root_7_4_5_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_7_4_5_b28_b6
            · exact ok_root_7_4_5_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
            · exact ok_root_7_4_5_b28_b8
            · exact ok_root_7_4_5_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2294)
            · exact ok_root_7_4_5_b28_b10
            · exact ok_root_7_4_5_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
            · exact ok_root_7_4_5_b28_b12
            · exact ok_root_7_4_5_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
            · exact ok_root_7_4_5_b28_b14
            · exact ok_root_7_4_5_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2447)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2443)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2420)
            · exact ok_root_7_4_5_b28_b16
            · exact ok_root_7_4_5_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2442)
            · exact ok_root_7_4_5_b28_b18
            · exact ok_root_7_4_5_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2444)
            · exact ok_root_7_4_5_b28_b20
            · exact ok_root_7_4_5_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2446)
            · exact ok_root_7_4_5_b28_b22
            · exact ok_root_7_4_5_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2478)
            · exact ok_root_7_4_5_b28_b24
            · exact ok_root_7_4_5_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2544)
            · exact ok_root_7_4_5_b28_b26
            · exact ok_root_7_4_5_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
            · exact ok_root_7_4_5_b28_b28
            · exact ok_root_7_4_5_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2605)
            · exact ok_root_7_4_5_b28_b30
            · exact ok_root_7_4_5_b28_b31

private theorem ok_root_7_4_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_1.r T3_7.r T4_4.l T5_5.r suffix2638 = some suffix2765 := by decide +kernel

private theorem ok_root_7_4_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_1.r T3_7.r T4_4.r T5_5.l suffix2765 = some suffix2978 := by decide +kernel

private theorem ok_root_7_4_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_1.r T3_7.r T4_4.r T5_5.r suffix2978 = some suffix3021 := by decide +kernel

private theorem ok_root_7_4_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_7.v).add T4_4.v).add T5_5.v) T1_2 T2_1 T3_7 T4_4 T5_5 suffix1195 = some suffix3021 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_7 T4_4 T5_5 suffix1196 = some suffix3021
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1204)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1201)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1200)
            · exact ok_root_7_4_5_b0
            · exact ok_root_7_4_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1201)
            · exact ok_root_7_4_5_b2
            · exact ok_root_7_4_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1203)
            · exact ok_root_7_4_5_b4
            · exact ok_root_7_4_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1204)
            · exact ok_root_7_4_5_b6
            · exact ok_root_7_4_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
            · exact ok_root_7_4_5_b8
            · exact ok_root_7_4_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
            · exact ok_root_7_4_5_b10
            · exact ok_root_7_4_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1442)
            · exact ok_root_7_4_5_b12
            · exact ok_root_7_4_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
            · exact ok_root_7_4_5_b14
            · exact ok_root_7_4_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1464)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1456)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
            · exact ok_root_7_4_5_b16
            · exact ok_root_7_4_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1455)
            · exact ok_root_7_4_5_b18
            · exact ok_root_7_4_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1461)
            · exact ok_root_7_4_5_b20
            · exact ok_root_7_4_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1463)
            · exact ok_root_7_4_5_b22
            · exact ok_root_7_4_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2133)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1850)
            · exact ok_root_7_4_5_b24
            · exact ok_root_7_4_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2099)
            · exact ok_root_7_4_5_b26
            · exact ok_root_7_4_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
            · exact ok_root_7_4_5_b28
            · exact ok_root_7_4_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2978)
            · exact ok_root_7_4_5_b30
            · exact ok_root_7_4_5_b31

private theorem ok_root_7_4_6 : run_root_7_4 T5_6 suffix3021 = some suffix3027 := by decide +kernel

private theorem ok_root_7_4_7 : run_root_7_4 T5_7 suffix3027 = some suffix3027 := by decide +kernel

private theorem ok_root_7_4_8 : run_root_7_4 T5_8 suffix3027 = some suffix3027 := by decide +kernel

private theorem ok_root_7_4_9 : run_root_7_4 T5_9 suffix3027 = some suffix3027 := by decide +kernel

private theorem ok_root_7_4_10 : run_root_7_4 T5_10 suffix3027 = some suffix3027 := by decide +kernel

private theorem ok_root_7_4_11 : run_root_7_4 T5_11 suffix3027 = some suffix3027 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix422 = some suffix3027 := by
  have h12 : allH [] run_root_7_4 suffix3027 = some suffix3027 := rfl
  have h11 := prepend (f := run_root_7_4) ok_root_7_4_11 h12
  have h10 := prepend (f := run_root_7_4) ok_root_7_4_10 h11
  have h9 := prepend (f := run_root_7_4) ok_root_7_4_9 h10
  have h8 := prepend (f := run_root_7_4) ok_root_7_4_8 h9
  have h7 := prepend (f := run_root_7_4) ok_root_7_4_7 h8
  have h6 := prepend (f := run_root_7_4) ok_root_7_4_6 h7
  have h5 := prepend (f := run_root_7_4) ok_root_7_4_5 h6
  have h4 := prepend (f := run_root_7_4) ok_root_7_4_4 h5
  have h3 := prepend (f := run_root_7_4) ok_root_7_4_3 h4
  have h2 := prepend (f := run_root_7_4) ok_root_7_4_2 h3
  have h1 := prepend (f := run_root_7_4) ok_root_7_4_1 h2
  have h0 := prepend (f := run_root_7_4) ok_root_7_4_0 h1
  exact h0

private theorem ok_root_7_5 : run_root_7 T4_5 suffix3027 = some suffix3031 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix3031 = some suffix3031 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix3031 = some suffix3031 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix3031 = some suffix3033 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix3033 = some suffix3085 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix3085 = some suffix3101 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix3101 = some suffix3102 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix161 = some suffix3102 := by
  have h12 : allH [] run_root_7 suffix3102 = some suffix3102 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add v.v) T1_2 T2_1 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix3102 = some suffix3106 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix3106 = some suffix3109 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix3109 = some suffix3110 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix3110 = some suffix3121 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix3121 = some suffix3151 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix3151 = some suffix3152 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix3152 = some suffix3152 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix3152 = some suffix3152 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix3152 = some suffix3154 := by decide +kernel

private noncomputable def run_root_8_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_9.v).add v.v) T1_2 T2_1 T3_8 T4_9 v

private theorem ok_root_8_9_0 : run_root_8_9 T5_0 suffix3154 = some suffix3154 := by decide +kernel

private theorem ok_root_8_9_1 : run_root_8_9 T5_1 suffix3154 = some suffix3155 := by decide +kernel

private theorem ok_root_8_9_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.l T4_9.l T5_2.l suffix3156 = some suffix3159 := by decide +kernel

private theorem ok_root_8_9_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.l T4_9.l T5_2.r suffix3159 = some suffix3176 := by decide +kernel

private theorem ok_root_8_9_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.l T4_9.r T5_2.l suffix3176 = some suffix3193 := by decide +kernel

private theorem ok_root_8_9_2_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.l.l T4_9.r.l T5_2.r.l suffix3194 = some suffix3195 := by decide +kernel

private theorem ok_root_8_9_2_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.l.l T4_9.r.l T5_2.r.r suffix3195 = some suffix3206 := by decide +kernel

private theorem ok_root_8_9_2_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.l.l T4_9.r.r T5_2.r.l suffix3206 = some suffix3207 := by decide +kernel

private theorem ok_root_8_9_2_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.l.l T4_9.r.r T5_2.r.r suffix3207 = some suffix3220 := by decide +kernel

private theorem ok_root_8_9_2_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.l.r T4_9.r.l T5_2.r.l suffix3220 = some suffix3244 := by decide +kernel

private theorem ok_root_8_9_2_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.l.r T4_9.r.l T5_2.r.r suffix3244 = some suffix3266 := by decide +kernel

private theorem ok_root_8_9_2_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.l.r T4_9.r.r T5_2.r.l suffix3266 = some suffix3299 := by decide +kernel

private theorem ok_root_8_9_2_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.l.r T4_9.r.r T5_2.r.r suffix3299 = some suffix3331 := by decide +kernel

private theorem ok_root_8_9_2_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.l.l T4_9.r.l T5_2.r.l suffix3331 = some suffix3351 := by decide +kernel

private theorem ok_root_8_9_2_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.l.l T4_9.r.l T5_2.r.r suffix3351 = some suffix3352 := by decide +kernel

private theorem ok_root_8_9_2_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.l.l T4_9.r.r T5_2.r.l suffix3352 = some suffix3376 := by decide +kernel

private theorem ok_root_8_9_2_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.l.l T4_9.r.r T5_2.r.r suffix3376 = some suffix3377 := by decide +kernel

private theorem ok_root_8_9_2_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.l.r T4_9.r.l T5_2.r.l suffix3377 = some suffix3401 := by decide +kernel

private theorem ok_root_8_9_2_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.l.r T4_9.r.l T5_2.r.r suffix3401 = some suffix3434 := by decide +kernel

private theorem ok_root_8_9_2_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.l.r T4_9.r.r T5_2.r.l suffix3434 = some suffix3464 := by decide +kernel

private theorem ok_root_8_9_2_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.l.r T4_9.r.r T5_2.r.r suffix3464 = some suffix3497 := by decide +kernel

private theorem ok_root_8_9_2_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.l.l T4_9.r.l T5_2.r.l suffix3497 = some suffix3498 := by decide +kernel

private theorem ok_root_8_9_2_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.l.l T4_9.r.l T5_2.r.r suffix3498 = some suffix3499 := by decide +kernel

private theorem ok_root_8_9_2_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.l.l T4_9.r.r T5_2.r.l suffix3499 = some suffix3528 := by decide +kernel

private theorem ok_root_8_9_2_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.l.l T4_9.r.r T5_2.r.r suffix3528 = some suffix3548 := by decide +kernel

private theorem ok_root_8_9_2_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.l.r T4_9.r.l T5_2.r.l suffix3548 = some suffix3567 := by decide +kernel

private theorem ok_root_8_9_2_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.l.r T4_9.r.l T5_2.r.r suffix3567 = some suffix3587 := by decide +kernel

private theorem ok_root_8_9_2_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.l.r T4_9.r.r T5_2.r.l suffix3587 = some suffix3620 := by decide +kernel

private theorem ok_root_8_9_2_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.l.r T4_9.r.r T5_2.r.r suffix3620 = some suffix3653 := by decide +kernel

private theorem ok_root_8_9_2_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.l.l T4_9.r.l T5_2.r.l suffix3653 = some suffix3661 := by decide +kernel

private theorem ok_root_8_9_2_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.l.l T4_9.r.l T5_2.r.r suffix3661 = some suffix3662 := by decide +kernel

private theorem ok_root_8_9_2_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.l.l T4_9.r.r T5_2.r.l suffix3662 = some suffix3684 := by decide +kernel

private theorem ok_root_8_9_2_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.l.l T4_9.r.r T5_2.r.r suffix3684 = some suffix3717 := by decide +kernel

private theorem ok_root_8_9_2_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.l.r T4_9.r.l T5_2.r.l suffix3717 = some suffix3738 := by decide +kernel

private theorem ok_root_8_9_2_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.l.r T4_9.r.l T5_2.r.r suffix3738 = some suffix3771 := by decide +kernel

private theorem ok_root_8_9_2_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.l.r T4_9.r.r T5_2.r.l suffix3771 = some suffix3803 := by decide +kernel

private theorem ok_root_8_9_2_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.l.r T4_9.r.r T5_2.r.r suffix3803 = some suffix3836 := by decide +kernel

private theorem ok_root_8_9_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.l T4_9.r T5_2.r suffix3193 = some suffix3836 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_1.l T3_8.l T4_9.r T5_2.r suffix3194 = some suffix3836
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3497)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3195)
            · exact ok_root_8_9_2_b3_b0
            · exact ok_root_8_9_2_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3207)
            · exact ok_root_8_9_2_b3_b2
            · exact ok_root_8_9_2_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
            · exact ok_root_8_9_2_b3_b4
            · exact ok_root_8_9_2_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3299)
            · exact ok_root_8_9_2_b3_b6
            · exact ok_root_8_9_2_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3377)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
            · exact ok_root_8_9_2_b3_b8
            · exact ok_root_8_9_2_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3376)
            · exact ok_root_8_9_2_b3_b10
            · exact ok_root_8_9_2_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3401)
            · exact ok_root_8_9_2_b3_b12
            · exact ok_root_8_9_2_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3464)
            · exact ok_root_8_9_2_b3_b14
            · exact ok_root_8_9_2_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3498)
            · exact ok_root_8_9_2_b3_b16
            · exact ok_root_8_9_2_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
            · exact ok_root_8_9_2_b3_b18
            · exact ok_root_8_9_2_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3567)
            · exact ok_root_8_9_2_b3_b20
            · exact ok_root_8_9_2_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3620)
            · exact ok_root_8_9_2_b3_b22
            · exact ok_root_8_9_2_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3661)
            · exact ok_root_8_9_2_b3_b24
            · exact ok_root_8_9_2_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3684)
            · exact ok_root_8_9_2_b3_b26
            · exact ok_root_8_9_2_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3738)
            · exact ok_root_8_9_2_b3_b28
            · exact ok_root_8_9_2_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3803)
            · exact ok_root_8_9_2_b3_b30
            · exact ok_root_8_9_2_b3_b31

private theorem ok_root_8_9_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.r T4_9.l T5_2.l suffix3836 = some suffix3837 := by decide +kernel

private theorem ok_root_8_9_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.r T4_9.l T5_2.r suffix3837 = some suffix3838 := by decide +kernel

private theorem ok_root_8_9_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.r T4_9.r T5_2.l suffix3838 = some suffix3845 := by decide +kernel

private theorem ok_root_8_9_2_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.l T5_2.r.l suffix3846 = some suffix3852 := by decide +kernel

private theorem ok_root_8_9_2_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.l T5_2.r.r suffix3852 = some suffix3865 := by decide +kernel

private theorem ok_root_8_9_2_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.r T5_2.r.l suffix3865 = some suffix3885 := by decide +kernel

private theorem ok_root_8_9_2_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.r T5_2.r.r suffix3885 = some suffix3914 := by decide +kernel

private theorem ok_root_8_9_2_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.l T5_2.r.l suffix3914 = some suffix3915 := by decide +kernel

private theorem ok_root_8_9_2_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.l T5_2.r.r suffix3915 = some suffix3916 := by decide +kernel

private theorem ok_root_8_9_2_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.r T5_2.r.l suffix3916 = some suffix3917 := by decide +kernel

private theorem ok_root_8_9_2_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.r T5_2.r.r suffix3917 = some suffix3924 := by decide +kernel

private theorem ok_root_8_9_2_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.l T5_2.r.l suffix3924 = some suffix3925 := by decide +kernel

private theorem ok_root_8_9_2_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.l T5_2.r.r suffix3925 = some suffix3954 := by decide +kernel

private theorem ok_root_8_9_2_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.r T5_2.r.l suffix3954 = some suffix3976 := by decide +kernel

private theorem ok_root_8_9_2_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.r T5_2.r.r suffix3976 = some suffix4009 := by decide +kernel

private theorem ok_root_8_9_2_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.l T5_2.r.l suffix4009 = some suffix4010 := by decide +kernel

private theorem ok_root_8_9_2_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.l T5_2.r.r suffix4010 = some suffix4017 := by decide +kernel

private theorem ok_root_8_9_2_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.r T5_2.r.l suffix4017 = some suffix4018 := by decide +kernel

private theorem ok_root_8_9_2_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.r T5_2.r.r suffix4018 = some suffix4043 := by decide +kernel

private theorem ok_root_8_9_2_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.l T5_2.r.l suffix4043 = some suffix4044 := by decide +kernel

private theorem ok_root_8_9_2_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.l T5_2.r.r suffix4044 = some suffix4058 := by decide +kernel

private theorem ok_root_8_9_2_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.r T5_2.r.l suffix4058 = some suffix4089 := by decide +kernel

private theorem ok_root_8_9_2_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.r T5_2.r.r suffix4089 = some suffix4122 := by decide +kernel

private theorem ok_root_8_9_2_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.l T5_2.r.l suffix4122 = some suffix4123 := by decide +kernel

private theorem ok_root_8_9_2_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.l T5_2.r.r suffix4123 = some suffix4124 := by decide +kernel

private theorem ok_root_8_9_2_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.r T5_2.r.l suffix4124 = some suffix4132 := by decide +kernel

private theorem ok_root_8_9_2_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.r T5_2.r.r suffix4132 = some suffix4156 := by decide +kernel

private theorem ok_root_8_9_2_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.l T5_2.r.l suffix4156 = some suffix4157 := by decide +kernel

private theorem ok_root_8_9_2_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.l T5_2.r.r suffix4157 = some suffix4187 := by decide +kernel

private theorem ok_root_8_9_2_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.r T5_2.r.l suffix4187 = some suffix4220 := by decide +kernel

private theorem ok_root_8_9_2_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.r T5_2.r.r suffix4220 = some suffix4253 := by decide +kernel

private theorem ok_root_8_9_2_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.l T5_2.r.l suffix4253 = some suffix4254 := by decide +kernel

private theorem ok_root_8_9_2_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.l T5_2.r.r suffix4254 = some suffix4255 := by decide +kernel

private theorem ok_root_8_9_2_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.r T5_2.r.l suffix4255 = some suffix4256 := by decide +kernel

private theorem ok_root_8_9_2_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.r T5_2.r.r suffix4256 = some suffix4289 := by decide +kernel

private theorem ok_root_8_9_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.r T4_9.r T5_2.r suffix3845 = some suffix4289 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_1.l T3_8.r T4_9.r T5_2.r suffix3846 = some suffix4289
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3924)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3852)
            · exact ok_root_8_9_2_b7_b0
            · exact ok_root_8_9_2_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3885)
            · exact ok_root_8_9_2_b7_b2
            · exact ok_root_8_9_2_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3915)
            · exact ok_root_8_9_2_b7_b4
            · exact ok_root_8_9_2_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3917)
            · exact ok_root_8_9_2_b7_b6
            · exact ok_root_8_9_2_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4009)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3925)
            · exact ok_root_8_9_2_b7_b8
            · exact ok_root_8_9_2_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3976)
            · exact ok_root_8_9_2_b7_b10
            · exact ok_root_8_9_2_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
            · exact ok_root_8_9_2_b7_b12
            · exact ok_root_8_9_2_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4018)
            · exact ok_root_8_9_2_b7_b14
            · exact ok_root_8_9_2_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
            · exact ok_root_8_9_2_b7_b16
            · exact ok_root_8_9_2_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4089)
            · exact ok_root_8_9_2_b7_b18
            · exact ok_root_8_9_2_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4123)
            · exact ok_root_8_9_2_b7_b20
            · exact ok_root_8_9_2_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4132)
            · exact ok_root_8_9_2_b7_b22
            · exact ok_root_8_9_2_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_9_2_b7_b24
            · exact ok_root_8_9_2_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4220)
            · exact ok_root_8_9_2_b7_b26
            · exact ok_root_8_9_2_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4254)
            · exact ok_root_8_9_2_b7_b28
            · exact ok_root_8_9_2_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4256)
            · exact ok_root_8_9_2_b7_b30
            · exact ok_root_8_9_2_b7_b31

private theorem ok_root_8_9_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.l T4_9.l T5_2.l suffix4289 = some suffix4289 := by decide +kernel

private theorem ok_root_8_9_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.l T4_9.l T5_2.r suffix4289 = some suffix4290 := by decide +kernel

private theorem ok_root_8_9_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.l T4_9.r T5_2.l suffix4290 = some suffix4291 := by decide +kernel

private theorem ok_root_8_9_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.l T4_9.r T5_2.r suffix4291 = some suffix4437 := by decide +kernel

private theorem ok_root_8_9_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.r T4_9.l T5_2.l suffix4437 = some suffix4437 := by decide +kernel

private theorem ok_root_8_9_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.r T4_9.l T5_2.r suffix4437 = some suffix4438 := by decide +kernel

private theorem ok_root_8_9_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.r T4_9.r T5_2.l suffix4438 = some suffix4439 := by decide +kernel

private theorem ok_root_8_9_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.r T4_9.r T5_2.r suffix4439 = some suffix4604 := by decide +kernel

private theorem ok_root_8_9_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.l T4_9.l T5_2.l suffix4604 = some suffix4605 := by decide +kernel

private theorem ok_root_8_9_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.l T4_9.l T5_2.r suffix4605 = some suffix4606 := by decide +kernel

private theorem ok_root_8_9_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.l T4_9.r T5_2.l suffix4606 = some suffix4611 := by decide +kernel

private theorem ok_root_8_9_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.l T4_9.r T5_2.r suffix4611 = some suffix4725 := by decide +kernel

private theorem ok_root_8_9_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.r T4_9.l T5_2.l suffix4725 = some suffix4725 := by decide +kernel

private theorem ok_root_8_9_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.r T4_9.l T5_2.r suffix4725 = some suffix4726 := by decide +kernel

private theorem ok_root_8_9_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.r T4_9.r T5_2.l suffix4726 = some suffix4729 := by decide +kernel

private theorem ok_root_8_9_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.r T4_9.r T5_2.r suffix4729 = some suffix4872 := by decide +kernel

private theorem ok_root_8_9_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.l T4_9.l T5_2.l suffix4872 = some suffix4872 := by decide +kernel

private theorem ok_root_8_9_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.l T4_9.l T5_2.r suffix4872 = some suffix4873 := by decide +kernel

private theorem ok_root_8_9_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.l T4_9.r T5_2.l suffix4873 = some suffix4874 := by decide +kernel

private theorem ok_root_8_9_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.l T4_9.r T5_2.r suffix4874 = some suffix4910 := by decide +kernel

private theorem ok_root_8_9_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.r T4_9.l T5_2.l suffix4910 = some suffix4910 := by decide +kernel

private theorem ok_root_8_9_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.r T4_9.l T5_2.r suffix4910 = some suffix4911 := by decide +kernel

private theorem ok_root_8_9_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.r T4_9.r T5_2.l suffix4911 = some suffix4912 := by decide +kernel

private theorem ok_root_8_9_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.r T4_9.r T5_2.r suffix4912 = some suffix4993 := by decide +kernel

private theorem ok_root_8_9_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_9.v).add T5_2.v) T1_2 T2_1 T3_8 T4_9 T5_2 suffix3155 = some suffix4993 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_8 T4_9 T5_2 suffix3156 = some suffix4993
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4604)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4289)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
            · exact ok_root_8_9_2_b0
            · exact ok_root_8_9_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
            · exact ok_root_8_9_2_b2
            · exact ok_root_8_9_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3837)
            · exact ok_root_8_9_2_b4
            · exact ok_root_8_9_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3845)
            · exact ok_root_8_9_2_b6
            · exact ok_root_8_9_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4289)
            · exact ok_root_8_9_2_b8
            · exact ok_root_8_9_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4291)
            · exact ok_root_8_9_2_b10
            · exact ok_root_8_9_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4437)
            · exact ok_root_8_9_2_b12
            · exact ok_root_8_9_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4439)
            · exact ok_root_8_9_2_b14
            · exact ok_root_8_9_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4872)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4725)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4605)
            · exact ok_root_8_9_2_b16
            · exact ok_root_8_9_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4611)
            · exact ok_root_8_9_2_b18
            · exact ok_root_8_9_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4725)
            · exact ok_root_8_9_2_b20
            · exact ok_root_8_9_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4729)
            · exact ok_root_8_9_2_b22
            · exact ok_root_8_9_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4910)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4872)
            · exact ok_root_8_9_2_b24
            · exact ok_root_8_9_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4874)
            · exact ok_root_8_9_2_b26
            · exact ok_root_8_9_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4910)
            · exact ok_root_8_9_2_b28
            · exact ok_root_8_9_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4912)
            · exact ok_root_8_9_2_b30
            · exact ok_root_8_9_2_b31

private theorem ok_root_8_9_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_9.l T5_3.l suffix4994 = some suffix4998 := by decide +kernel

private theorem ok_root_8_9_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_9.l T5_3.r suffix4998 = some suffix4998 := by decide +kernel

private theorem ok_root_8_9_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_9.r T5_3.l suffix4998 = some suffix5167 := by decide +kernel

private theorem ok_root_8_9_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_9.r T5_3.r suffix5167 = some suffix5168 := by decide +kernel

private theorem ok_root_8_9_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_9.l T5_3.l suffix5168 = some suffix5171 := by decide +kernel

private theorem ok_root_8_9_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_9.l T5_3.r suffix5171 = some suffix5171 := by decide +kernel

private theorem ok_root_8_9_3_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.l T5_3.l.l suffix5172 = some suffix5174 := by decide +kernel

private theorem ok_root_8_9_3_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.l T5_3.l.r suffix5174 = some suffix5174 := by decide +kernel

private theorem ok_root_8_9_3_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.r T5_3.l.l suffix5174 = some suffix5189 := by decide +kernel

private theorem ok_root_8_9_3_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.r T5_3.l.r suffix5189 = some suffix5190 := by decide +kernel

private theorem ok_root_8_9_3_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.l T5_3.l.l suffix5190 = some suffix5191 := by decide +kernel

private theorem ok_root_8_9_3_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.l T5_3.l.r suffix5191 = some suffix5191 := by decide +kernel

private theorem ok_root_8_9_3_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.r T5_3.l.l suffix5191 = some suffix5196 := by decide +kernel

private theorem ok_root_8_9_3_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.r T5_3.l.r suffix5196 = some suffix5197 := by decide +kernel

private theorem ok_root_8_9_3_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.l T5_3.l.l suffix5197 = some suffix5214 := by decide +kernel

private theorem ok_root_8_9_3_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.l T5_3.l.r suffix5214 = some suffix5215 := by decide +kernel

private theorem ok_root_8_9_3_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.r T5_3.l.l suffix5215 = some suffix5248 := by decide +kernel

private theorem ok_root_8_9_3_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.r T5_3.l.r suffix5248 = some suffix5265 := by decide +kernel

private theorem ok_root_8_9_3_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.l T5_3.l.l suffix5265 = some suffix5271 := by decide +kernel

private theorem ok_root_8_9_3_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.l T5_3.l.r suffix5271 = some suffix5272 := by decide +kernel

private theorem ok_root_8_9_3_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.r T5_3.l.l suffix5272 = some suffix5299 := by decide +kernel

private theorem ok_root_8_9_3_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.r T5_3.l.r suffix5299 = some suffix5300 := by decide +kernel

private theorem ok_root_8_9_3_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.l T5_3.l.l suffix5300 = some suffix5301 := by decide +kernel

private theorem ok_root_8_9_3_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.l T5_3.l.r suffix5301 = some suffix5301 := by decide +kernel

private theorem ok_root_8_9_3_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.r T5_3.l.l suffix5301 = some suffix5326 := by decide +kernel

private theorem ok_root_8_9_3_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.r T5_3.l.r suffix5326 = some suffix5327 := by decide +kernel

private theorem ok_root_8_9_3_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.l T5_3.l.l suffix5327 = some suffix5328 := by decide +kernel

private theorem ok_root_8_9_3_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.l T5_3.l.r suffix5328 = some suffix5328 := by decide +kernel

private theorem ok_root_8_9_3_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.r T5_3.l.l suffix5328 = some suffix5344 := by decide +kernel

private theorem ok_root_8_9_3_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.r T5_3.l.r suffix5344 = some suffix5345 := by decide +kernel

private theorem ok_root_8_9_3_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.l T5_3.l.l suffix5345 = some suffix5370 := by decide +kernel

private theorem ok_root_8_9_3_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.l T5_3.l.r suffix5370 = some suffix5371 := by decide +kernel

private theorem ok_root_8_9_3_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.r T5_3.l.l suffix5371 = some suffix5404 := by decide +kernel

private theorem ok_root_8_9_3_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.r T5_3.l.r suffix5404 = some suffix5431 := by decide +kernel

private theorem ok_root_8_9_3_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.l T5_3.l.l suffix5431 = some suffix5445 := by decide +kernel

private theorem ok_root_8_9_3_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.l T5_3.l.r suffix5445 = some suffix5446 := by decide +kernel

private theorem ok_root_8_9_3_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.r T5_3.l.l suffix5446 = some suffix5479 := by decide +kernel

private theorem ok_root_8_9_3_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.r T5_3.l.r suffix5479 = some suffix5499 := by decide +kernel

private theorem ok_root_8_9_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_9.r T5_3.l suffix5171 = some suffix5499 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_1.l T3_8.r T4_9.r T5_3.l suffix5172 = some suffix5499
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5300)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5197)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5190)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
            · exact ok_root_8_9_3_b6_b0
            · exact ok_root_8_9_3_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5189)
            · exact ok_root_8_9_3_b6_b2
            · exact ok_root_8_9_3_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5191)
            · exact ok_root_8_9_3_b6_b4
            · exact ok_root_8_9_3_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5196)
            · exact ok_root_8_9_3_b6_b6
            · exact ok_root_8_9_3_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5214)
            · exact ok_root_8_9_3_b6_b8
            · exact ok_root_8_9_3_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5248)
            · exact ok_root_8_9_3_b6_b10
            · exact ok_root_8_9_3_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5271)
            · exact ok_root_8_9_3_b6_b12
            · exact ok_root_8_9_3_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5299)
            · exact ok_root_8_9_3_b6_b14
            · exact ok_root_8_9_3_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5345)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5327)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
            · exact ok_root_8_9_3_b6_b16
            · exact ok_root_8_9_3_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5326)
            · exact ok_root_8_9_3_b6_b18
            · exact ok_root_8_9_3_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5328)
            · exact ok_root_8_9_3_b6_b20
            · exact ok_root_8_9_3_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5344)
            · exact ok_root_8_9_3_b6_b22
            · exact ok_root_8_9_3_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5370)
            · exact ok_root_8_9_3_b6_b24
            · exact ok_root_8_9_3_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
            · exact ok_root_8_9_3_b6_b26
            · exact ok_root_8_9_3_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5445)
            · exact ok_root_8_9_3_b6_b28
            · exact ok_root_8_9_3_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5479)
            · exact ok_root_8_9_3_b6_b30
            · exact ok_root_8_9_3_b6_b31

private theorem ok_root_8_9_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_9.r T5_3.r suffix5499 = some suffix5504 := by decide +kernel

private theorem ok_root_8_9_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_9.l T5_3.l suffix5504 = some suffix5505 := by decide +kernel

private theorem ok_root_8_9_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_9.l T5_3.r suffix5505 = some suffix5505 := by decide +kernel

private theorem ok_root_8_9_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_9.r T5_3.l suffix5505 = some suffix5667 := by decide +kernel

private theorem ok_root_8_9_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_9.r T5_3.r suffix5667 = some suffix5672 := by decide +kernel

private theorem ok_root_8_9_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.r T4_9.l T5_3.l suffix5672 = some suffix5673 := by decide +kernel

private theorem ok_root_8_9_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.r T4_9.l T5_3.r suffix5673 = some suffix5674 := by decide +kernel

private theorem ok_root_8_9_3_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_3.l.l suffix5675 = some suffix5700 := by decide +kernel

private theorem ok_root_8_9_3_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_3.l.r suffix5700 = some suffix5701 := by decide +kernel

private theorem ok_root_8_9_3_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_3.l.l suffix5701 = some suffix5734 := by decide +kernel

private theorem ok_root_8_9_3_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_3.l.r suffix5734 = some suffix5767 := by decide +kernel

private theorem ok_root_8_9_3_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_9.r.l T5_3.l.l suffix5767 = some suffix5768 := by decide +kernel

private theorem ok_root_8_9_3_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_9.r.l T5_3.l.r suffix5768 = some suffix5769 := by decide +kernel

private theorem ok_root_8_9_3_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_9.r.r T5_3.l.l suffix5769 = some suffix5800 := by decide +kernel

private theorem ok_root_8_9_3_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_9.r.r T5_3.l.r suffix5800 = some suffix5829 := by decide +kernel

private theorem ok_root_8_9_3_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_8.r.l T4_9.r.l T5_3.l.l suffix5829 = some suffix5830 := by decide +kernel

private theorem ok_root_8_9_3_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_8.r.l T4_9.r.l T5_3.l.r suffix5830 = some suffix5831 := by decide +kernel

private theorem ok_root_8_9_3_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_8.r.l T4_9.r.r T5_3.l.l suffix5831 = some suffix5832 := by decide +kernel

private theorem ok_root_8_9_3_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_8.r.l T4_9.r.r T5_3.l.r suffix5832 = some suffix5833 := by decide +kernel

private theorem ok_root_8_9_3_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_8.r.r T4_9.r.l T5_3.l.l suffix5833 = some suffix5834 := by decide +kernel

private theorem ok_root_8_9_3_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_8.r.r T4_9.r.l T5_3.l.r suffix5834 = some suffix5835 := by decide +kernel

private theorem ok_root_8_9_3_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_8.r.r T4_9.r.r T5_3.l.l suffix5835 = some suffix5836 := by decide +kernel

private theorem ok_root_8_9_3_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_8.r.r T4_9.r.r T5_3.l.r suffix5836 = some suffix5837 := by decide +kernel

private theorem ok_root_8_9_3_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_8.r.l T4_9.r.l T5_3.l.l suffix5837 = some suffix5868 := by decide +kernel

private theorem ok_root_8_9_3_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_8.r.l T4_9.r.l T5_3.l.r suffix5868 = some suffix5869 := by decide +kernel

private theorem ok_root_8_9_3_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_8.r.l T4_9.r.r T5_3.l.l suffix5869 = some suffix5902 := by decide +kernel

private theorem ok_root_8_9_3_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_8.r.l T4_9.r.r T5_3.l.r suffix5902 = some suffix5935 := by decide +kernel

private theorem ok_root_8_9_3_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_8.r.r T4_9.r.l T5_3.l.l suffix5935 = some suffix5936 := by decide +kernel

private theorem ok_root_8_9_3_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_8.r.r T4_9.r.l T5_3.l.r suffix5936 = some suffix5937 := by decide +kernel

private theorem ok_root_8_9_3_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_8.r.r T4_9.r.r T5_3.l.l suffix5937 = some suffix5970 := by decide +kernel

private theorem ok_root_8_9_3_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_8.r.r T4_9.r.r T5_3.l.r suffix5970 = some suffix6003 := by decide +kernel

private theorem ok_root_8_9_3_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_8.r.l T4_9.r.l T5_3.l.l suffix6003 = some suffix6004 := by decide +kernel

private theorem ok_root_8_9_3_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_8.r.l T4_9.r.l T5_3.l.r suffix6004 = some suffix6005 := by decide +kernel

private theorem ok_root_8_9_3_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_8.r.l T4_9.r.r T5_3.l.l suffix6005 = some suffix6038 := by decide +kernel

private theorem ok_root_8_9_3_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_8.r.l T4_9.r.r T5_3.l.r suffix6038 = some suffix6071 := by decide +kernel

private theorem ok_root_8_9_3_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_8.r.r T4_9.r.l T5_3.l.l suffix6071 = some suffix6072 := by decide +kernel

private theorem ok_root_8_9_3_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_8.r.r T4_9.r.l T5_3.l.r suffix6072 = some suffix6073 := by decide +kernel

private theorem ok_root_8_9_3_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_8.r.r T4_9.r.r T5_3.l.l suffix6073 = some suffix6104 := by decide +kernel

private theorem ok_root_8_9_3_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_8.r.r T4_9.r.r T5_3.l.r suffix6104 = some suffix6137 := by decide +kernel

private theorem ok_root_8_9_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.r T4_9.r T5_3.l suffix5674 = some suffix6137 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_1.r T3_8.r T4_9.r T5_3.l suffix5675 = some suffix6137
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5837)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5767)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5700)
            · exact ok_root_8_9_3_b14_b0
            · exact ok_root_8_9_3_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5734)
            · exact ok_root_8_9_3_b14_b2
            · exact ok_root_8_9_3_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5768)
            · exact ok_root_8_9_3_b14_b4
            · exact ok_root_8_9_3_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5800)
            · exact ok_root_8_9_3_b14_b6
            · exact ok_root_8_9_3_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5833)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5830)
            · exact ok_root_8_9_3_b14_b8
            · exact ok_root_8_9_3_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5832)
            · exact ok_root_8_9_3_b14_b10
            · exact ok_root_8_9_3_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5834)
            · exact ok_root_8_9_3_b14_b12
            · exact ok_root_8_9_3_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5836)
            · exact ok_root_8_9_3_b14_b14
            · exact ok_root_8_9_3_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6003)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5935)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5868)
            · exact ok_root_8_9_3_b14_b16
            · exact ok_root_8_9_3_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5902)
            · exact ok_root_8_9_3_b14_b18
            · exact ok_root_8_9_3_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5936)
            · exact ok_root_8_9_3_b14_b20
            · exact ok_root_8_9_3_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5970)
            · exact ok_root_8_9_3_b14_b22
            · exact ok_root_8_9_3_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6004)
            · exact ok_root_8_9_3_b14_b24
            · exact ok_root_8_9_3_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6038)
            · exact ok_root_8_9_3_b14_b26
            · exact ok_root_8_9_3_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
            · exact ok_root_8_9_3_b14_b28
            · exact ok_root_8_9_3_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6104)
            · exact ok_root_8_9_3_b14_b30
            · exact ok_root_8_9_3_b14_b31

private theorem ok_root_8_9_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.r T4_9.r T5_3.r suffix6137 = some suffix6175 := by decide +kernel

private theorem ok_root_8_9_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.l T4_9.l T5_3.l suffix6175 = some suffix6175 := by decide +kernel

private theorem ok_root_8_9_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.l T4_9.l T5_3.r suffix6175 = some suffix6175 := by decide +kernel

private theorem ok_root_8_9_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.l T4_9.r T5_3.l suffix6175 = some suffix6209 := by decide +kernel

private theorem ok_root_8_9_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.l T4_9.r T5_3.r suffix6209 = some suffix6209 := by decide +kernel

private theorem ok_root_8_9_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.r T4_9.l T5_3.l suffix6209 = some suffix6209 := by decide +kernel

private theorem ok_root_8_9_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.r T4_9.l T5_3.r suffix6209 = some suffix6209 := by decide +kernel

private theorem ok_root_8_9_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.r T4_9.r T5_3.l suffix6209 = some suffix6363 := by decide +kernel

private theorem ok_root_8_9_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.r T4_9.r T5_3.r suffix6363 = some suffix6364 := by decide +kernel

private theorem ok_root_8_9_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.l T4_9.l T5_3.l suffix6364 = some suffix6365 := by decide +kernel

private theorem ok_root_8_9_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.l T4_9.l T5_3.r suffix6365 = some suffix6365 := by decide +kernel

private theorem ok_root_8_9_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.l T4_9.r T5_3.l suffix6365 = some suffix6436 := by decide +kernel

private theorem ok_root_8_9_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.l T4_9.r T5_3.r suffix6436 = some suffix6438 := by decide +kernel

private theorem ok_root_8_9_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_9.l T5_3.l suffix6438 = some suffix6439 := by decide +kernel

private theorem ok_root_8_9_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_9.l T5_3.r suffix6439 = some suffix6439 := by decide +kernel

private theorem ok_root_8_9_3_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_9.r.l T5_3.l.l suffix6440 = some suffix6441 := by decide +kernel

private theorem ok_root_8_9_3_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_9.r.l T5_3.l.r suffix6441 = some suffix6442 := by decide +kernel

private theorem ok_root_8_9_3_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_9.r.r T5_3.l.l suffix6442 = some suffix6475 := by decide +kernel

private theorem ok_root_8_9_3_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_9.r.r T5_3.l.r suffix6475 = some suffix6506 := by decide +kernel

private theorem ok_root_8_9_3_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_9.r.l T5_3.l.l suffix6506 = some suffix6507 := by decide +kernel

private theorem ok_root_8_9_3_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_9.r.l T5_3.l.r suffix6507 = some suffix6508 := by decide +kernel

private theorem ok_root_8_9_3_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_9.r.r T5_3.l.l suffix6508 = some suffix6541 := by decide +kernel

private theorem ok_root_8_9_3_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_9.r.r T5_3.l.r suffix6541 = some suffix6574 := by decide +kernel

private theorem ok_root_8_9_3_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_9.r.l T5_3.l.l suffix6574 = some suffix6575 := by decide +kernel

private theorem ok_root_8_9_3_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_9.r.l T5_3.l.r suffix6575 = some suffix6576 := by decide +kernel

private theorem ok_root_8_9_3_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_9.r.r T5_3.l.l suffix6576 = some suffix6607 := by decide +kernel

private theorem ok_root_8_9_3_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_9.r.r T5_3.l.r suffix6607 = some suffix6632 := by decide +kernel

private theorem ok_root_8_9_3_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_9.r.l T5_3.l.l suffix6632 = some suffix6633 := by decide +kernel

private theorem ok_root_8_9_3_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_9.r.l T5_3.l.r suffix6633 = some suffix6634 := by decide +kernel

private theorem ok_root_8_9_3_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_9.r.r T5_3.l.l suffix6634 = some suffix6667 := by decide +kernel

private theorem ok_root_8_9_3_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_9.r.r T5_3.l.r suffix6667 = some suffix6700 := by decide +kernel

private theorem ok_root_8_9_3_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_9.r.l T5_3.l.l suffix6700 = some suffix6701 := by decide +kernel

private theorem ok_root_8_9_3_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_9.r.l T5_3.l.r suffix6701 = some suffix6701 := by decide +kernel

private theorem ok_root_8_9_3_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_9.r.r T5_3.l.l suffix6701 = some suffix6702 := by decide +kernel

private theorem ok_root_8_9_3_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_9.r.r T5_3.l.r suffix6702 = some suffix6703 := by decide +kernel

private theorem ok_root_8_9_3_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_9.r.l T5_3.l.l suffix6703 = some suffix6704 := by decide +kernel

private theorem ok_root_8_9_3_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_9.r.l T5_3.l.r suffix6704 = some suffix6704 := by decide +kernel

private theorem ok_root_8_9_3_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_9.r.r T5_3.l.l suffix6704 = some suffix6705 := by decide +kernel

private theorem ok_root_8_9_3_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_9.r.r T5_3.l.r suffix6705 = some suffix6706 := by decide +kernel

private theorem ok_root_8_9_3_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_9.r.l T5_3.l.l suffix6706 = some suffix6706 := by decide +kernel

private theorem ok_root_8_9_3_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_9.r.l T5_3.l.r suffix6706 = some suffix6706 := by decide +kernel

private theorem ok_root_8_9_3_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_9.r.r T5_3.l.l suffix6706 = some suffix6707 := by decide +kernel

private theorem ok_root_8_9_3_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_9.r.r T5_3.l.r suffix6707 = some suffix6708 := by decide +kernel

private theorem ok_root_8_9_3_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_9.r.l T5_3.l.l suffix6708 = some suffix6708 := by decide +kernel

private theorem ok_root_8_9_3_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_9.r.l T5_3.l.r suffix6708 = some suffix6708 := by decide +kernel

private theorem ok_root_8_9_3_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_9.r.r T5_3.l.l suffix6708 = some suffix6709 := by decide +kernel

private theorem ok_root_8_9_3_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_9.r.r T5_3.l.r suffix6709 = some suffix6710 := by decide +kernel

private theorem ok_root_8_9_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_9.r T5_3.l suffix6439 = some suffix6710 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_8.r T4_9.r T5_3.l suffix6440 = some suffix6710
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6700)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6574)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6441)
            · exact ok_root_8_9_3_b30_b0
            · exact ok_root_8_9_3_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6475)
            · exact ok_root_8_9_3_b30_b2
            · exact ok_root_8_9_3_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6507)
            · exact ok_root_8_9_3_b30_b4
            · exact ok_root_8_9_3_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6541)
            · exact ok_root_8_9_3_b30_b6
            · exact ok_root_8_9_3_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6632)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6575)
            · exact ok_root_8_9_3_b30_b8
            · exact ok_root_8_9_3_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6607)
            · exact ok_root_8_9_3_b30_b10
            · exact ok_root_8_9_3_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6633)
            · exact ok_root_8_9_3_b30_b12
            · exact ok_root_8_9_3_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6667)
            · exact ok_root_8_9_3_b30_b14
            · exact ok_root_8_9_3_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6706)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6701)
            · exact ok_root_8_9_3_b30_b16
            · exact ok_root_8_9_3_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6702)
            · exact ok_root_8_9_3_b30_b18
            · exact ok_root_8_9_3_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6704)
            · exact ok_root_8_9_3_b30_b20
            · exact ok_root_8_9_3_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6705)
            · exact ok_root_8_9_3_b30_b22
            · exact ok_root_8_9_3_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6706)
            · exact ok_root_8_9_3_b30_b24
            · exact ok_root_8_9_3_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6707)
            · exact ok_root_8_9_3_b30_b26
            · exact ok_root_8_9_3_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6708)
            · exact ok_root_8_9_3_b30_b28
            · exact ok_root_8_9_3_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6709)
            · exact ok_root_8_9_3_b30_b30
            · exact ok_root_8_9_3_b30_b31

private theorem ok_root_8_9_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_9.r T5_3.r suffix6710 = some suffix6722 := by decide +kernel

private theorem ok_root_8_9_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_9.v).add T5_3.v) T1_2 T2_1 T3_8 T4_9 T5_3 suffix4993 = some suffix6722 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_8 T4_9 T5_3 suffix4994 = some suffix6722
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6175)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4998)
            · exact ok_root_8_9_3_b0
            · exact ok_root_8_9_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5167)
            · exact ok_root_8_9_3_b2
            · exact ok_root_8_9_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
            · exact ok_root_8_9_3_b4
            · exact ok_root_8_9_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5499)
            · exact ok_root_8_9_3_b6
            · exact ok_root_8_9_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5505)
            · exact ok_root_8_9_3_b8
            · exact ok_root_8_9_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5667)
            · exact ok_root_8_9_3_b10
            · exact ok_root_8_9_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5673)
            · exact ok_root_8_9_3_b12
            · exact ok_root_8_9_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6137)
            · exact ok_root_8_9_3_b14
            · exact ok_root_8_9_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6364)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6175)
            · exact ok_root_8_9_3_b16
            · exact ok_root_8_9_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
            · exact ok_root_8_9_3_b18
            · exact ok_root_8_9_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
            · exact ok_root_8_9_3_b20
            · exact ok_root_8_9_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6363)
            · exact ok_root_8_9_3_b22
            · exact ok_root_8_9_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6438)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6365)
            · exact ok_root_8_9_3_b24
            · exact ok_root_8_9_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6436)
            · exact ok_root_8_9_3_b26
            · exact ok_root_8_9_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6439)
            · exact ok_root_8_9_3_b28
            · exact ok_root_8_9_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6710)
            · exact ok_root_8_9_3_b30
            · exact ok_root_8_9_3_b31

private theorem ok_root_8_9_4 : run_root_8_9 T5_4 suffix6722 = some suffix6724 := by decide +kernel

private theorem ok_root_8_9_5 : run_root_8_9 T5_5 suffix6724 = some suffix6724 := by decide +kernel

private theorem ok_root_8_9_6 : run_root_8_9 T5_6 suffix6724 = some suffix6724 := by decide +kernel

private theorem ok_root_8_9_7 : run_root_8_9 T5_7 suffix6724 = some suffix6724 := by decide +kernel

private theorem ok_root_8_9_8 : run_root_8_9 T5_8 suffix6724 = some suffix6724 := by decide +kernel

private theorem ok_root_8_9_9 : run_root_8_9 T5_9 suffix6724 = some suffix6724 := by decide +kernel

private theorem ok_root_8_9_10 : run_root_8_9 T5_10 suffix6724 = some suffix6724 := by decide +kernel

private theorem ok_root_8_9_11 : run_root_8_9 T5_11 suffix6724 = some suffix6724 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix3154 = some suffix6724 := by
  have h12 : allH [] run_root_8_9 suffix6724 = some suffix6724 := rfl
  have h11 := prepend (f := run_root_8_9) ok_root_8_9_11 h12
  have h10 := prepend (f := run_root_8_9) ok_root_8_9_10 h11
  have h9 := prepend (f := run_root_8_9) ok_root_8_9_9 h10
  have h8 := prepend (f := run_root_8_9) ok_root_8_9_8 h9
  have h7 := prepend (f := run_root_8_9) ok_root_8_9_7 h8
  have h6 := prepend (f := run_root_8_9) ok_root_8_9_6 h7
  have h5 := prepend (f := run_root_8_9) ok_root_8_9_5 h6
  have h4 := prepend (f := run_root_8_9) ok_root_8_9_4 h5
  have h3 := prepend (f := run_root_8_9) ok_root_8_9_3 h4
  have h2 := prepend (f := run_root_8_9) ok_root_8_9_2 h3
  have h1 := prepend (f := run_root_8_9) ok_root_8_9_1 h2
  have h0 := prepend (f := run_root_8_9) ok_root_8_9_0 h1
  exact h0

private noncomputable def run_root_8_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_10.v).add v.v) T1_2 T2_1 T3_8 T4_10 v

private theorem ok_root_8_10_0 : run_root_8_10 T5_0 suffix6724 = some suffix6724 := by decide +kernel

private theorem ok_root_8_10_1 : run_root_8_10 T5_1 suffix6724 = some suffix6725 := by decide +kernel

private theorem ok_root_8_10_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.l T4_10.l T5_2.l suffix6726 = some suffix6735 := by decide +kernel

private theorem ok_root_8_10_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.l T4_10.l T5_2.r suffix6735 = some suffix6936 := by decide +kernel

private theorem ok_root_8_10_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.l T4_10.r T5_2.l suffix6936 = some suffix6937 := by decide +kernel

private theorem ok_root_8_10_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.l T4_10.r T5_2.r suffix6937 = some suffix6938 := by decide +kernel

private theorem ok_root_8_10_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.r T4_10.l T5_2.l suffix6938 = some suffix6943 := by decide +kernel

private theorem ok_root_8_10_2_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.l suffix6944 = some suffix6945 := by decide +kernel

private theorem ok_root_8_10_2_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.r suffix6945 = some suffix6967 := by decide +kernel

private theorem ok_root_8_10_2_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.l suffix6967 = some suffix6968 := by decide +kernel

private theorem ok_root_8_10_2_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.r suffix6968 = some suffix6969 := by decide +kernel

private theorem ok_root_8_10_2_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.l suffix6969 = some suffix6970 := by decide +kernel

private theorem ok_root_8_10_2_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.r suffix6970 = some suffix6976 := by decide +kernel

private theorem ok_root_8_10_2_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.l suffix6976 = some suffix6976 := by decide +kernel

private theorem ok_root_8_10_2_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.r suffix6976 = some suffix6977 := by decide +kernel

private theorem ok_root_8_10_2_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.l suffix6977 = some suffix6978 := by decide +kernel

private theorem ok_root_8_10_2_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.r suffix6978 = some suffix7011 := by decide +kernel

private theorem ok_root_8_10_2_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.l suffix7011 = some suffix7012 := by decide +kernel

private theorem ok_root_8_10_2_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.r suffix7012 = some suffix7013 := by decide +kernel

private theorem ok_root_8_10_2_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.l suffix7013 = some suffix7014 := by decide +kernel

private theorem ok_root_8_10_2_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.r suffix7014 = some suffix7036 := by decide +kernel

private theorem ok_root_8_10_2_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.l suffix7036 = some suffix7036 := by decide +kernel

private theorem ok_root_8_10_2_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.r suffix7036 = some suffix7037 := by decide +kernel

private theorem ok_root_8_10_2_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.l suffix7037 = some suffix7069 := by decide +kernel

private theorem ok_root_8_10_2_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.r suffix7069 = some suffix7102 := by decide +kernel

private theorem ok_root_8_10_2_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.l suffix7102 = some suffix7103 := by decide +kernel

private theorem ok_root_8_10_2_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.r suffix7103 = some suffix7132 := by decide +kernel

private theorem ok_root_8_10_2_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.l suffix7132 = some suffix7143 := by decide +kernel

private theorem ok_root_8_10_2_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.r suffix7143 = some suffix7172 := by decide +kernel

private theorem ok_root_8_10_2_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.l suffix7172 = some suffix7173 := by decide +kernel

private theorem ok_root_8_10_2_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.r suffix7173 = some suffix7189 := by decide +kernel

private theorem ok_root_8_10_2_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.l suffix7189 = some suffix7221 := by decide +kernel

private theorem ok_root_8_10_2_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.r suffix7221 = some suffix7254 := by decide +kernel

private theorem ok_root_8_10_2_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.l suffix7254 = some suffix7255 := by decide +kernel

private theorem ok_root_8_10_2_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.r suffix7255 = some suffix7288 := by decide +kernel

private theorem ok_root_8_10_2_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.l suffix7288 = some suffix7306 := by decide +kernel

private theorem ok_root_8_10_2_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.r suffix7306 = some suffix7339 := by decide +kernel

private theorem ok_root_8_10_2_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.l suffix7339 = some suffix7340 := by decide +kernel

private theorem ok_root_8_10_2_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.r suffix7340 = some suffix7367 := by decide +kernel

private theorem ok_root_8_10_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.r T4_10.l T5_2.r suffix6943 = some suffix7367 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_1.l T3_8.r T4_10.l T5_2.r suffix6944 = some suffix7367
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7037)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6977)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6945)
            · exact ok_root_8_10_2_b5_b0
            · exact ok_root_8_10_2_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6968)
            · exact ok_root_8_10_2_b5_b2
            · exact ok_root_8_10_2_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6970)
            · exact ok_root_8_10_2_b5_b4
            · exact ok_root_8_10_2_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6976)
            · exact ok_root_8_10_2_b5_b6
            · exact ok_root_8_10_2_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7013)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6978)
            · exact ok_root_8_10_2_b5_b8
            · exact ok_root_8_10_2_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7012)
            · exact ok_root_8_10_2_b5_b10
            · exact ok_root_8_10_2_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7014)
            · exact ok_root_8_10_2_b5_b12
            · exact ok_root_8_10_2_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7036)
            · exact ok_root_8_10_2_b5_b14
            · exact ok_root_8_10_2_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7189)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
            · exact ok_root_8_10_2_b5_b16
            · exact ok_root_8_10_2_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7103)
            · exact ok_root_8_10_2_b5_b18
            · exact ok_root_8_10_2_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7143)
            · exact ok_root_8_10_2_b5_b20
            · exact ok_root_8_10_2_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7173)
            · exact ok_root_8_10_2_b5_b22
            · exact ok_root_8_10_2_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7221)
            · exact ok_root_8_10_2_b5_b24
            · exact ok_root_8_10_2_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7255)
            · exact ok_root_8_10_2_b5_b26
            · exact ok_root_8_10_2_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7306)
            · exact ok_root_8_10_2_b5_b28
            · exact ok_root_8_10_2_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7340)
            · exact ok_root_8_10_2_b5_b30
            · exact ok_root_8_10_2_b5_b31

private theorem ok_root_8_10_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.r T4_10.r T5_2.l suffix7367 = some suffix7367 := by decide +kernel

private theorem ok_root_8_10_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.r T4_10.r T5_2.r suffix7367 = some suffix7374 := by decide +kernel

private theorem ok_root_8_10_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.l T4_10.l T5_2.l suffix7374 = some suffix7375 := by decide +kernel

private theorem ok_root_8_10_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.l T4_10.l T5_2.r suffix7375 = some suffix7424 := by decide +kernel

private theorem ok_root_8_10_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.l T4_10.r T5_2.l suffix7424 = some suffix7424 := by decide +kernel

private theorem ok_root_8_10_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.l T4_10.r T5_2.r suffix7424 = some suffix7425 := by decide +kernel

private theorem ok_root_8_10_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.r T4_10.l T5_2.l suffix7425 = some suffix7426 := by decide +kernel

private theorem ok_root_8_10_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.r T4_10.l T5_2.r suffix7426 = some suffix7587 := by decide +kernel

private theorem ok_root_8_10_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.r T4_10.r T5_2.l suffix7587 = some suffix7587 := by decide +kernel

private theorem ok_root_8_10_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.r T4_10.r T5_2.r suffix7587 = some suffix7590 := by decide +kernel

private theorem ok_root_8_10_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.l T4_10.l T5_2.l suffix7590 = some suffix7591 := by decide +kernel

private theorem ok_root_8_10_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.l T4_10.l T5_2.r suffix7591 = some suffix7756 := by decide +kernel

private theorem ok_root_8_10_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.l T4_10.r T5_2.l suffix7756 = some suffix7757 := by decide +kernel

private theorem ok_root_8_10_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.l T4_10.r T5_2.r suffix7757 = some suffix7758 := by decide +kernel

private theorem ok_root_8_10_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.r T4_10.l T5_2.l suffix7758 = some suffix7759 := by decide +kernel

private theorem ok_root_8_10_2_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.l T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.l suffix7760 = some suffix7788 := by decide +kernel

private theorem ok_root_8_10_2_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.l T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.r suffix7788 = some suffix7821 := by decide +kernel

private theorem ok_root_8_10_2_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.l T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.l suffix7821 = some suffix7822 := by decide +kernel

private theorem ok_root_8_10_2_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.l T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.r suffix7822 = some suffix7855 := by decide +kernel

private theorem ok_root_8_10_2_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.l T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.l suffix7855 = some suffix7867 := by decide +kernel

private theorem ok_root_8_10_2_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.l T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.r suffix7867 = some suffix7896 := by decide +kernel

private theorem ok_root_8_10_2_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.l T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.l suffix7896 = some suffix7897 := by decide +kernel

private theorem ok_root_8_10_2_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.l T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.r suffix7897 = some suffix7928 := by decide +kernel

private theorem ok_root_8_10_2_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.l T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.l suffix7928 = some suffix7961 := by decide +kernel

private theorem ok_root_8_10_2_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.l T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.r suffix7961 = some suffix7994 := by decide +kernel

private theorem ok_root_8_10_2_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.l T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.l suffix7994 = some suffix7995 := by decide +kernel

private theorem ok_root_8_10_2_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.l T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.r suffix7995 = some suffix8028 := by decide +kernel

private theorem ok_root_8_10_2_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.l T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.l suffix8028 = some suffix8029 := by decide +kernel

private theorem ok_root_8_10_2_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.l T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.r suffix8029 = some suffix8062 := by decide +kernel

private theorem ok_root_8_10_2_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.l T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.l suffix8062 = some suffix8063 := by decide +kernel

private theorem ok_root_8_10_2_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.l T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.r suffix8063 = some suffix8096 := by decide +kernel

private theorem ok_root_8_10_2_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.l suffix8096 = some suffix8097 := by decide +kernel

private theorem ok_root_8_10_2_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.r suffix8097 = some suffix8098 := by decide +kernel

private theorem ok_root_8_10_2_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.l suffix8098 = some suffix8099 := by decide +kernel

private theorem ok_root_8_10_2_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.r suffix8099 = some suffix8100 := by decide +kernel

private theorem ok_root_8_10_2_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.l suffix8100 = some suffix8101 := by decide +kernel

private theorem ok_root_8_10_2_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.r suffix8101 = some suffix8102 := by decide +kernel

private theorem ok_root_8_10_2_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.l suffix8102 = some suffix8103 := by decide +kernel

private theorem ok_root_8_10_2_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.r suffix8103 = some suffix8104 := by decide +kernel

private theorem ok_root_8_10_2_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.l suffix8104 = some suffix8105 := by decide +kernel

private theorem ok_root_8_10_2_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.r suffix8105 = some suffix8138 := by decide +kernel

private theorem ok_root_8_10_2_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.l suffix8138 = some suffix8139 := by decide +kernel

private theorem ok_root_8_10_2_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.r suffix8139 = some suffix8172 := by decide +kernel

private theorem ok_root_8_10_2_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.l suffix8172 = some suffix8173 := by decide +kernel

private theorem ok_root_8_10_2_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.r suffix8173 = some suffix8202 := by decide +kernel

private theorem ok_root_8_10_2_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.l suffix8202 = some suffix8203 := by decide +kernel

private theorem ok_root_8_10_2_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.r suffix8203 = some suffix8236 := by decide +kernel

private theorem ok_root_8_10_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.r T4_10.l T5_2.r suffix7759 = some suffix8236 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.l T3_8.r T4_10.l T5_2.r suffix7760 = some suffix8236
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8096)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7928)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7855)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7788)
            · exact ok_root_8_10_2_b21_b0
            · exact ok_root_8_10_2_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7822)
            · exact ok_root_8_10_2_b21_b2
            · exact ok_root_8_10_2_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7867)
            · exact ok_root_8_10_2_b21_b4
            · exact ok_root_8_10_2_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7897)
            · exact ok_root_8_10_2_b21_b6
            · exact ok_root_8_10_2_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7961)
            · exact ok_root_8_10_2_b21_b8
            · exact ok_root_8_10_2_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7995)
            · exact ok_root_8_10_2_b21_b10
            · exact ok_root_8_10_2_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8029)
            · exact ok_root_8_10_2_b21_b12
            · exact ok_root_8_10_2_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8063)
            · exact ok_root_8_10_2_b21_b14
            · exact ok_root_8_10_2_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8100)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8097)
            · exact ok_root_8_10_2_b21_b16
            · exact ok_root_8_10_2_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8099)
            · exact ok_root_8_10_2_b21_b18
            · exact ok_root_8_10_2_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
            · exact ok_root_8_10_2_b21_b20
            · exact ok_root_8_10_2_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
            · exact ok_root_8_10_2_b21_b22
            · exact ok_root_8_10_2_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8105)
            · exact ok_root_8_10_2_b21_b24
            · exact ok_root_8_10_2_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8139)
            · exact ok_root_8_10_2_b21_b26
            · exact ok_root_8_10_2_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8173)
            · exact ok_root_8_10_2_b21_b28
            · exact ok_root_8_10_2_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8203)
            · exact ok_root_8_10_2_b21_b30
            · exact ok_root_8_10_2_b21_b31

private theorem ok_root_8_10_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.r T4_10.r T5_2.l suffix8236 = some suffix8237 := by decide +kernel

private theorem ok_root_8_10_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.r T4_10.r T5_2.r suffix8237 = some suffix8283 := by decide +kernel

private theorem ok_root_8_10_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.l T4_10.l T5_2.l suffix8283 = some suffix8284 := by decide +kernel

private theorem ok_root_8_10_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.l T4_10.l T5_2.r suffix8284 = some suffix8363 := by decide +kernel

private theorem ok_root_8_10_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.l T4_10.r T5_2.l suffix8363 = some suffix8363 := by decide +kernel

private theorem ok_root_8_10_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.l T4_10.r T5_2.r suffix8363 = some suffix8366 := by decide +kernel

private theorem ok_root_8_10_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.r T4_10.l T5_2.l suffix8366 = some suffix8367 := by decide +kernel

private theorem ok_root_8_10_2_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.l.l T5_2.r.l suffix8368 = some suffix8369 := by decide +kernel

private theorem ok_root_8_10_2_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.l.l T5_2.r.r suffix8369 = some suffix8402 := by decide +kernel

private theorem ok_root_8_10_2_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.l.r T5_2.r.l suffix8402 = some suffix8403 := by decide +kernel

private theorem ok_root_8_10_2_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.l.r T5_2.r.r suffix8403 = some suffix8436 := by decide +kernel

private theorem ok_root_8_10_2_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.l.l T5_2.r.l suffix8436 = some suffix8437 := by decide +kernel

private theorem ok_root_8_10_2_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.l.l T5_2.r.r suffix8437 = some suffix8470 := by decide +kernel

private theorem ok_root_8_10_2_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.l.r T5_2.r.l suffix8470 = some suffix8471 := by decide +kernel

private theorem ok_root_8_10_2_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.l.r T5_2.r.r suffix8471 = some suffix8504 := by decide +kernel

private theorem ok_root_8_10_2_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.l.l T5_2.r.l suffix8504 = some suffix8505 := by decide +kernel

private theorem ok_root_8_10_2_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.l.l T5_2.r.r suffix8505 = some suffix8506 := by decide +kernel

private theorem ok_root_8_10_2_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.l.r T5_2.r.l suffix8506 = some suffix8506 := by decide +kernel

private theorem ok_root_8_10_2_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.l.r T5_2.r.r suffix8506 = some suffix8507 := by decide +kernel

private theorem ok_root_8_10_2_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.l.l T5_2.r.l suffix8507 = some suffix8508 := by decide +kernel

private theorem ok_root_8_10_2_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.l.l T5_2.r.r suffix8508 = some suffix8509 := by decide +kernel

private theorem ok_root_8_10_2_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.l.r T5_2.r.l suffix8509 = some suffix8510 := by decide +kernel

private theorem ok_root_8_10_2_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.l.r T5_2.r.r suffix8510 = some suffix8511 := by decide +kernel

private theorem ok_root_8_10_2_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.l.l T5_2.r.l suffix8511 = some suffix8512 := by decide +kernel

private theorem ok_root_8_10_2_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.l.l T5_2.r.r suffix8512 = some suffix8543 := by decide +kernel

private theorem ok_root_8_10_2_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.l.r T5_2.r.l suffix8543 = some suffix8544 := by decide +kernel

private theorem ok_root_8_10_2_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.l.r T5_2.r.r suffix8544 = some suffix8575 := by decide +kernel

private theorem ok_root_8_10_2_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.l.l T5_2.r.l suffix8575 = some suffix8576 := by decide +kernel

private theorem ok_root_8_10_2_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.l.l T5_2.r.r suffix8576 = some suffix8609 := by decide +kernel

private theorem ok_root_8_10_2_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.l.r T5_2.r.l suffix8609 = some suffix8610 := by decide +kernel

private theorem ok_root_8_10_2_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.l.r T5_2.r.r suffix8610 = some suffix8643 := by decide +kernel

private theorem ok_root_8_10_2_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.l T5_2.r.l suffix8643 = some suffix8643 := by decide +kernel

private theorem ok_root_8_10_2_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.l T5_2.r.r suffix8643 = some suffix8644 := by decide +kernel

private theorem ok_root_8_10_2_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.r T5_2.r.l suffix8644 = some suffix8644 := by decide +kernel

private theorem ok_root_8_10_2_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.r T5_2.r.r suffix8644 = some suffix8645 := by decide +kernel

private theorem ok_root_8_10_2_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.l T5_2.r.l suffix8645 = some suffix8645 := by decide +kernel

private theorem ok_root_8_10_2_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.l T5_2.r.r suffix8645 = some suffix8646 := by decide +kernel

private theorem ok_root_8_10_2_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.r T5_2.r.l suffix8646 = some suffix8646 := by decide +kernel

private theorem ok_root_8_10_2_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.r T5_2.r.r suffix8646 = some suffix8647 := by decide +kernel

private theorem ok_root_8_10_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.r T4_10.l T5_2.r suffix8367 = some suffix8647 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_8.r T4_10.l T5_2.r suffix8368 = some suffix8647
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8511)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
            · exact ok_root_8_10_2_b29_b0
            · exact ok_root_8_10_2_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8403)
            · exact ok_root_8_10_2_b29_b2
            · exact ok_root_8_10_2_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8437)
            · exact ok_root_8_10_2_b29_b4
            · exact ok_root_8_10_2_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8471)
            · exact ok_root_8_10_2_b29_b6
            · exact ok_root_8_10_2_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8507)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8505)
            · exact ok_root_8_10_2_b29_b8
            · exact ok_root_8_10_2_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
            · exact ok_root_8_10_2_b29_b10
            · exact ok_root_8_10_2_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8508)
            · exact ok_root_8_10_2_b29_b12
            · exact ok_root_8_10_2_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8510)
            · exact ok_root_8_10_2_b29_b14
            · exact ok_root_8_10_2_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8643)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8512)
            · exact ok_root_8_10_2_b29_b16
            · exact ok_root_8_10_2_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8544)
            · exact ok_root_8_10_2_b29_b18
            · exact ok_root_8_10_2_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8576)
            · exact ok_root_8_10_2_b29_b20
            · exact ok_root_8_10_2_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8610)
            · exact ok_root_8_10_2_b29_b22
            · exact ok_root_8_10_2_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8645)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8643)
            · exact ok_root_8_10_2_b29_b24
            · exact ok_root_8_10_2_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
            · exact ok_root_8_10_2_b29_b26
            · exact ok_root_8_10_2_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8645)
            · exact ok_root_8_10_2_b29_b28
            · exact ok_root_8_10_2_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
            · exact ok_root_8_10_2_b29_b30
            · exact ok_root_8_10_2_b29_b31

private theorem ok_root_8_10_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.r T4_10.r T5_2.l suffix8647 = some suffix8647 := by decide +kernel

private theorem ok_root_8_10_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.r T4_10.r T5_2.r suffix8647 = some suffix8664 := by decide +kernel

private theorem ok_root_8_10_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_10.v).add T5_2.v) T1_2 T2_1 T3_8 T4_10 T5_2 suffix6725 = some suffix8664 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_8 T4_10 T5_2 suffix6726 = some suffix8664
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7590)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7374)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6938)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6735)
            · exact ok_root_8_10_2_b0
            · exact ok_root_8_10_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6937)
            · exact ok_root_8_10_2_b2
            · exact ok_root_8_10_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
            · exact ok_root_8_10_2_b4
            · exact ok_root_8_10_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
            · exact ok_root_8_10_2_b6
            · exact ok_root_8_10_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7375)
            · exact ok_root_8_10_2_b8
            · exact ok_root_8_10_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7424)
            · exact ok_root_8_10_2_b10
            · exact ok_root_8_10_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7426)
            · exact ok_root_8_10_2_b12
            · exact ok_root_8_10_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7587)
            · exact ok_root_8_10_2_b14
            · exact ok_root_8_10_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8283)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7591)
            · exact ok_root_8_10_2_b16
            · exact ok_root_8_10_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7757)
            · exact ok_root_8_10_2_b18
            · exact ok_root_8_10_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7759)
            · exact ok_root_8_10_2_b20
            · exact ok_root_8_10_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
            · exact ok_root_8_10_2_b22
            · exact ok_root_8_10_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8366)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8284)
            · exact ok_root_8_10_2_b24
            · exact ok_root_8_10_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8363)
            · exact ok_root_8_10_2_b26
            · exact ok_root_8_10_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8367)
            · exact ok_root_8_10_2_b28
            · exact ok_root_8_10_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8647)
            · exact ok_root_8_10_2_b30
            · exact ok_root_8_10_2_b31

private theorem ok_root_8_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_10.l T5_3.l suffix8665 = some suffix8762 := by decide +kernel

private theorem ok_root_8_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_10.l T5_3.r suffix8762 = some suffix8763 := by decide +kernel

private theorem ok_root_8_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_10.r T5_3.l suffix8763 = some suffix8764 := by decide +kernel

private theorem ok_root_8_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_10.r T5_3.r suffix8764 = some suffix8764 := by decide +kernel

private theorem ok_root_8_10_3_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.l suffix8765 = some suffix8766 := by decide +kernel

private theorem ok_root_8_10_3_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.r suffix8766 = some suffix8767 := by decide +kernel

private theorem ok_root_8_10_3_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.l suffix8767 = some suffix8768 := by decide +kernel

private theorem ok_root_8_10_3_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.r suffix8768 = some suffix8768 := by decide +kernel

private theorem ok_root_8_10_3_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.l suffix8768 = some suffix8769 := by decide +kernel

private theorem ok_root_8_10_3_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.r suffix8769 = some suffix8770 := by decide +kernel

private theorem ok_root_8_10_3_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.l suffix8770 = some suffix8771 := by decide +kernel

private theorem ok_root_8_10_3_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.r suffix8771 = some suffix8771 := by decide +kernel

private theorem ok_root_8_10_3_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.l suffix8771 = some suffix8803 := by decide +kernel

private theorem ok_root_8_10_3_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.r suffix8803 = some suffix8804 := by decide +kernel

private theorem ok_root_8_10_3_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.l suffix8804 = some suffix8805 := by decide +kernel

private theorem ok_root_8_10_3_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.r suffix8805 = some suffix8806 := by decide +kernel

private theorem ok_root_8_10_3_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.l suffix8806 = some suffix8832 := by decide +kernel

private theorem ok_root_8_10_3_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.r suffix8832 = some suffix8833 := by decide +kernel

private theorem ok_root_8_10_3_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.l suffix8833 = some suffix8834 := by decide +kernel

private theorem ok_root_8_10_3_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.r suffix8834 = some suffix8835 := by decide +kernel

private theorem ok_root_8_10_3_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.l suffix8835 = some suffix8862 := by decide +kernel

private theorem ok_root_8_10_3_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.r suffix8862 = some suffix8863 := by decide +kernel

private theorem ok_root_8_10_3_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.l suffix8863 = some suffix8864 := by decide +kernel

private theorem ok_root_8_10_3_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.r suffix8864 = some suffix8865 := by decide +kernel

private theorem ok_root_8_10_3_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.l suffix8865 = some suffix8890 := by decide +kernel

private theorem ok_root_8_10_3_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.r suffix8890 = some suffix8891 := by decide +kernel

private theorem ok_root_8_10_3_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.l suffix8891 = some suffix8892 := by decide +kernel

private theorem ok_root_8_10_3_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.r suffix8892 = some suffix8893 := by decide +kernel

private theorem ok_root_8_10_3_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.l suffix8893 = some suffix8926 := by decide +kernel

private theorem ok_root_8_10_3_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.r suffix8926 = some suffix8957 := by decide +kernel

private theorem ok_root_8_10_3_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.l suffix8957 = some suffix8989 := by decide +kernel

private theorem ok_root_8_10_3_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.r suffix8989 = some suffix8990 := by decide +kernel

private theorem ok_root_8_10_3_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.l suffix8990 = some suffix9023 := by decide +kernel

private theorem ok_root_8_10_3_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.r suffix9023 = some suffix9056 := by decide +kernel

private theorem ok_root_8_10_3_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.l suffix9056 = some suffix9089 := by decide +kernel

private theorem ok_root_8_10_3_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.r suffix9089 = some suffix9090 := by decide +kernel

private theorem ok_root_8_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_10.l T5_3.l suffix8764 = some suffix9090 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_1.l T3_8.r T4_10.l T5_3.l suffix8765 = some suffix9090
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8835)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8771)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8768)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8766)
            · exact ok_root_8_10_3_b4_b0
            · exact ok_root_8_10_3_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8768)
            · exact ok_root_8_10_3_b4_b2
            · exact ok_root_8_10_3_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8769)
            · exact ok_root_8_10_3_b4_b4
            · exact ok_root_8_10_3_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8771)
            · exact ok_root_8_10_3_b4_b6
            · exact ok_root_8_10_3_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8803)
            · exact ok_root_8_10_3_b4_b8
            · exact ok_root_8_10_3_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8805)
            · exact ok_root_8_10_3_b4_b10
            · exact ok_root_8_10_3_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8832)
            · exact ok_root_8_10_3_b4_b12
            · exact ok_root_8_10_3_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8834)
            · exact ok_root_8_10_3_b4_b14
            · exact ok_root_8_10_3_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8893)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8862)
            · exact ok_root_8_10_3_b4_b16
            · exact ok_root_8_10_3_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8864)
            · exact ok_root_8_10_3_b4_b18
            · exact ok_root_8_10_3_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8890)
            · exact ok_root_8_10_3_b4_b20
            · exact ok_root_8_10_3_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8892)
            · exact ok_root_8_10_3_b4_b22
            · exact ok_root_8_10_3_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8990)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8926)
            · exact ok_root_8_10_3_b4_b24
            · exact ok_root_8_10_3_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8989)
            · exact ok_root_8_10_3_b4_b26
            · exact ok_root_8_10_3_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9023)
            · exact ok_root_8_10_3_b4_b28
            · exact ok_root_8_10_3_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9089)
            · exact ok_root_8_10_3_b4_b30
            · exact ok_root_8_10_3_b4_b31

private theorem ok_root_8_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_10.l T5_3.r suffix9090 = some suffix9097 := by decide +kernel

private theorem ok_root_8_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_10.r T5_3.l suffix9097 = some suffix9104 := by decide +kernel

private theorem ok_root_8_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_10.r T5_3.r suffix9104 = some suffix9105 := by decide +kernel

private theorem ok_root_8_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_10.l T5_3.l suffix9105 = some suffix9257 := by decide +kernel

private theorem ok_root_8_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_10.l T5_3.r suffix9257 = some suffix9263 := by decide +kernel

private theorem ok_root_8_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_10.r T5_3.l suffix9263 = some suffix9264 := by decide +kernel

private theorem ok_root_8_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_10.r T5_3.r suffix9264 = some suffix9264 := by decide +kernel

private theorem ok_root_8_10_3_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_10.l.l T5_3.l.l suffix9265 = some suffix9298 := by decide +kernel

private theorem ok_root_8_10_3_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_10.l.l T5_3.l.r suffix9298 = some suffix9328 := by decide +kernel

private theorem ok_root_8_10_3_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_10.l.r T5_3.l.l suffix9328 = some suffix9329 := by decide +kernel

private theorem ok_root_8_10_3_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_10.l.r T5_3.l.r suffix9329 = some suffix9330 := by decide +kernel

private theorem ok_root_8_10_3_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_10.l.l T5_3.l.l suffix9330 = some suffix9362 := by decide +kernel

private theorem ok_root_8_10_3_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_10.l.l T5_3.l.r suffix9362 = some suffix9394 := by decide +kernel

private theorem ok_root_8_10_3_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_10.l.r T5_3.l.l suffix9394 = some suffix9395 := by decide +kernel

private theorem ok_root_8_10_3_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_10.l.r T5_3.l.r suffix9395 = some suffix9396 := by decide +kernel

private theorem ok_root_8_10_3_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_8.r.l T4_10.l.l T5_3.l.l suffix9396 = some suffix9397 := by decide +kernel

private theorem ok_root_8_10_3_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_8.r.l T4_10.l.l T5_3.l.r suffix9397 = some suffix9398 := by decide +kernel

private theorem ok_root_8_10_3_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_8.r.l T4_10.l.r T5_3.l.l suffix9398 = some suffix9399 := by decide +kernel

private theorem ok_root_8_10_3_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_8.r.l T4_10.l.r T5_3.l.r suffix9399 = some suffix9400 := by decide +kernel

private theorem ok_root_8_10_3_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_8.r.r T4_10.l.l T5_3.l.l suffix9400 = some suffix9401 := by decide +kernel

private theorem ok_root_8_10_3_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_8.r.r T4_10.l.l T5_3.l.r suffix9401 = some suffix9402 := by decide +kernel

private theorem ok_root_8_10_3_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_8.r.r T4_10.l.r T5_3.l.l suffix9402 = some suffix9403 := by decide +kernel

private theorem ok_root_8_10_3_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_8.r.r T4_10.l.r T5_3.l.r suffix9403 = some suffix9404 := by decide +kernel

private theorem ok_root_8_10_3_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_8.r.l T4_10.l.l T5_3.l.l suffix9404 = some suffix9437 := by decide +kernel

private theorem ok_root_8_10_3_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_8.r.l T4_10.l.l T5_3.l.r suffix9437 = some suffix9470 := by decide +kernel

private theorem ok_root_8_10_3_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_8.r.l T4_10.l.r T5_3.l.l suffix9470 = some suffix9503 := by decide +kernel

private theorem ok_root_8_10_3_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_8.r.l T4_10.l.r T5_3.l.r suffix9503 = some suffix9534 := by decide +kernel

private theorem ok_root_8_10_3_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_8.r.r T4_10.l.l T5_3.l.l suffix9534 = some suffix9567 := by decide +kernel

private theorem ok_root_8_10_3_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_8.r.r T4_10.l.l T5_3.l.r suffix9567 = some suffix9600 := by decide +kernel

private theorem ok_root_8_10_3_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_8.r.r T4_10.l.r T5_3.l.l suffix9600 = some suffix9633 := by decide +kernel

private theorem ok_root_8_10_3_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_8.r.r T4_10.l.r T5_3.l.r suffix9633 = some suffix9666 := by decide +kernel

private theorem ok_root_8_10_3_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_8.r.l T4_10.l.l T5_3.l.l suffix9666 = some suffix9699 := by decide +kernel

private theorem ok_root_8_10_3_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_8.r.l T4_10.l.l T5_3.l.r suffix9699 = some suffix9732 := by decide +kernel

private theorem ok_root_8_10_3_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_8.r.l T4_10.l.r T5_3.l.l suffix9732 = some suffix9758 := by decide +kernel

private theorem ok_root_8_10_3_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_8.r.l T4_10.l.r T5_3.l.r suffix9758 = some suffix9787 := by decide +kernel

private theorem ok_root_8_10_3_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_8.r.r T4_10.l.l T5_3.l.l suffix9787 = some suffix9820 := by decide +kernel

private theorem ok_root_8_10_3_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_8.r.r T4_10.l.l T5_3.l.r suffix9820 = some suffix9853 := by decide +kernel

private theorem ok_root_8_10_3_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_8.r.r T4_10.l.r T5_3.l.l suffix9853 = some suffix9884 := by decide +kernel

private theorem ok_root_8_10_3_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_8.r.r T4_10.l.r T5_3.l.r suffix9884 = some suffix9917 := by decide +kernel

private theorem ok_root_8_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.r T4_10.l T5_3.l suffix9264 = some suffix9917 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_1.r T3_8.r T4_10.l T5_3.l suffix9265 = some suffix9917
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9404)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9298)
            · exact ok_root_8_10_3_b12_b0
            · exact ok_root_8_10_3_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9329)
            · exact ok_root_8_10_3_b12_b2
            · exact ok_root_8_10_3_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9362)
            · exact ok_root_8_10_3_b12_b4
            · exact ok_root_8_10_3_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9395)
            · exact ok_root_8_10_3_b12_b6
            · exact ok_root_8_10_3_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9397)
            · exact ok_root_8_10_3_b12_b8
            · exact ok_root_8_10_3_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9399)
            · exact ok_root_8_10_3_b12_b10
            · exact ok_root_8_10_3_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9401)
            · exact ok_root_8_10_3_b12_b12
            · exact ok_root_8_10_3_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9403)
            · exact ok_root_8_10_3_b12_b14
            · exact ok_root_8_10_3_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9666)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9534)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9437)
            · exact ok_root_8_10_3_b12_b16
            · exact ok_root_8_10_3_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9503)
            · exact ok_root_8_10_3_b12_b18
            · exact ok_root_8_10_3_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9567)
            · exact ok_root_8_10_3_b12_b20
            · exact ok_root_8_10_3_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9633)
            · exact ok_root_8_10_3_b12_b22
            · exact ok_root_8_10_3_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9787)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9699)
            · exact ok_root_8_10_3_b12_b24
            · exact ok_root_8_10_3_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9758)
            · exact ok_root_8_10_3_b12_b26
            · exact ok_root_8_10_3_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9820)
            · exact ok_root_8_10_3_b12_b28
            · exact ok_root_8_10_3_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9884)
            · exact ok_root_8_10_3_b12_b30
            · exact ok_root_8_10_3_b12_b31

private theorem ok_root_8_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.r T4_10.l T5_3.r suffix9917 = some suffix10059 := by decide +kernel

private theorem ok_root_8_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.r T4_10.r T5_3.l suffix10059 = some suffix10068 := by decide +kernel

private theorem ok_root_8_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.r T4_10.r T5_3.r suffix10068 = some suffix10072 := by decide +kernel

private theorem ok_root_8_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.l T4_10.l T5_3.l suffix10072 = some suffix10180 := by decide +kernel

private theorem ok_root_8_10_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.l T4_10.l T5_3.r suffix10180 = some suffix10181 := by decide +kernel

private theorem ok_root_8_10_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.l T4_10.r T5_3.l suffix10181 = some suffix10185 := by decide +kernel

private theorem ok_root_8_10_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.l T4_10.r T5_3.r suffix10185 = some suffix10185 := by decide +kernel

private theorem ok_root_8_10_3_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.l suffix10186 = some suffix10214 := by decide +kernel

private theorem ok_root_8_10_3_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.r suffix10214 = some suffix10215 := by decide +kernel

private theorem ok_root_8_10_3_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.l suffix10215 = some suffix10239 := by decide +kernel

private theorem ok_root_8_10_3_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.r suffix10239 = some suffix10240 := by decide +kernel

private theorem ok_root_8_10_3_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.l suffix10240 = some suffix10270 := by decide +kernel

private theorem ok_root_8_10_3_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.r suffix10270 = some suffix10271 := by decide +kernel

private theorem ok_root_8_10_3_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.l suffix10271 = some suffix10272 := by decide +kernel

private theorem ok_root_8_10_3_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.r suffix10272 = some suffix10273 := by decide +kernel

private theorem ok_root_8_10_3_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.l suffix10273 = some suffix10306 := by decide +kernel

private theorem ok_root_8_10_3_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.r suffix10306 = some suffix10337 := by decide +kernel

private theorem ok_root_8_10_3_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.l suffix10337 = some suffix10370 := by decide +kernel

private theorem ok_root_8_10_3_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.r suffix10370 = some suffix10399 := by decide +kernel

private theorem ok_root_8_10_3_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.l suffix10399 = some suffix10432 := by decide +kernel

private theorem ok_root_8_10_3_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.r suffix10432 = some suffix10465 := by decide +kernel

private theorem ok_root_8_10_3_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.l suffix10465 = some suffix10498 := by decide +kernel

private theorem ok_root_8_10_3_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.r suffix10498 = some suffix10531 := by decide +kernel

private theorem ok_root_8_10_3_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.l suffix10531 = some suffix10532 := by decide +kernel

private theorem ok_root_8_10_3_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.r suffix10532 = some suffix10533 := by decide +kernel

private theorem ok_root_8_10_3_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.l suffix10533 = some suffix10534 := by decide +kernel

private theorem ok_root_8_10_3_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.r suffix10534 = some suffix10535 := by decide +kernel

private theorem ok_root_8_10_3_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.l suffix10535 = some suffix10536 := by decide +kernel

private theorem ok_root_8_10_3_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.r suffix10536 = some suffix10537 := by decide +kernel

private theorem ok_root_8_10_3_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.l suffix10537 = some suffix10538 := by decide +kernel

private theorem ok_root_8_10_3_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.r suffix10538 = some suffix10539 := by decide +kernel

private theorem ok_root_8_10_3_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.l suffix10539 = some suffix10571 := by decide +kernel

private theorem ok_root_8_10_3_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.r suffix10571 = some suffix10587 := by decide +kernel

private theorem ok_root_8_10_3_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.l suffix10587 = some suffix10618 := by decide +kernel

private theorem ok_root_8_10_3_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.r suffix10618 = some suffix10629 := by decide +kernel

private theorem ok_root_8_10_3_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.l suffix10629 = some suffix10662 := by decide +kernel

private theorem ok_root_8_10_3_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.r suffix10662 = some suffix10692 := by decide +kernel

private theorem ok_root_8_10_3_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.l suffix10692 = some suffix10725 := by decide +kernel

private theorem ok_root_8_10_3_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.r suffix10725 = some suffix10757 := by decide +kernel

private theorem ok_root_8_10_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.r T4_10.l T5_3.l suffix10185 = some suffix10757 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.l T3_8.r T4_10.l T5_3.l suffix10186 = some suffix10757
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10531)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10273)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10240)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10214)
            · exact ok_root_8_10_3_b20_b0
            · exact ok_root_8_10_3_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10239)
            · exact ok_root_8_10_3_b20_b2
            · exact ok_root_8_10_3_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10270)
            · exact ok_root_8_10_3_b20_b4
            · exact ok_root_8_10_3_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10272)
            · exact ok_root_8_10_3_b20_b6
            · exact ok_root_8_10_3_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10306)
            · exact ok_root_8_10_3_b20_b8
            · exact ok_root_8_10_3_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10370)
            · exact ok_root_8_10_3_b20_b10
            · exact ok_root_8_10_3_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10465)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10432)
            · exact ok_root_8_10_3_b20_b12
            · exact ok_root_8_10_3_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10498)
            · exact ok_root_8_10_3_b20_b14
            · exact ok_root_8_10_3_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10539)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10535)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10532)
            · exact ok_root_8_10_3_b20_b16
            · exact ok_root_8_10_3_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10534)
            · exact ok_root_8_10_3_b20_b18
            · exact ok_root_8_10_3_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10536)
            · exact ok_root_8_10_3_b20_b20
            · exact ok_root_8_10_3_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10538)
            · exact ok_root_8_10_3_b20_b22
            · exact ok_root_8_10_3_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10571)
            · exact ok_root_8_10_3_b20_b24
            · exact ok_root_8_10_3_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10618)
            · exact ok_root_8_10_3_b20_b26
            · exact ok_root_8_10_3_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10662)
            · exact ok_root_8_10_3_b20_b28
            · exact ok_root_8_10_3_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10725)
            · exact ok_root_8_10_3_b20_b30
            · exact ok_root_8_10_3_b20_b31

private theorem ok_root_8_10_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.r T4_10.l T5_3.r suffix10757 = some suffix10765 := by decide +kernel

private theorem ok_root_8_10_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_8.r T4_10.r T5_3.l suffix10765 = some suffix10919 := by decide +kernel

private theorem ok_root_8_10_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_8.r T4_10.r T5_3.r suffix10919 = some suffix10922 := by decide +kernel

private theorem ok_root_8_10_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.l T4_10.l T5_3.l suffix10922 = some suffix11097 := by decide +kernel

private theorem ok_root_8_10_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.l T4_10.l T5_3.r suffix11097 = some suffix11102 := by decide +kernel

private theorem ok_root_8_10_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.l T4_10.r T5_3.l suffix11102 = some suffix11110 := by decide +kernel

private theorem ok_root_8_10_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.l T4_10.r T5_3.r suffix11110 = some suffix11111 := by decide +kernel

private theorem ok_root_8_10_3_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.l.l T5_3.l.l suffix11112 = some suffix11145 := by decide +kernel

private theorem ok_root_8_10_3_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.l.l T5_3.l.r suffix11145 = some suffix11178 := by decide +kernel

private theorem ok_root_8_10_3_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.l.r T5_3.l.l suffix11178 = some suffix11211 := by decide +kernel

private theorem ok_root_8_10_3_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.l.r T5_3.l.r suffix11211 = some suffix11244 := by decide +kernel

private theorem ok_root_8_10_3_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.l.l T5_3.l.l suffix11244 = some suffix11277 := by decide +kernel

private theorem ok_root_8_10_3_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.l.l T5_3.l.r suffix11277 = some suffix11310 := by decide +kernel

private theorem ok_root_8_10_3_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.l.r T5_3.l.l suffix11310 = some suffix11343 := by decide +kernel

private theorem ok_root_8_10_3_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.l.r T5_3.l.r suffix11343 = some suffix11376 := by decide +kernel

private theorem ok_root_8_10_3_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.l.l T5_3.l.l suffix11376 = some suffix11409 := by decide +kernel

private theorem ok_root_8_10_3_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.l.l T5_3.l.r suffix11409 = some suffix11442 := by decide +kernel

private theorem ok_root_8_10_3_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.l.r T5_3.l.l suffix11442 = some suffix11475 := by decide +kernel

private theorem ok_root_8_10_3_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.l.r T5_3.l.r suffix11475 = some suffix11508 := by decide +kernel

private theorem ok_root_8_10_3_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.l.l T5_3.l.l suffix11508 = some suffix11541 := by decide +kernel

private theorem ok_root_8_10_3_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.l.l T5_3.l.r suffix11541 = some suffix11574 := by decide +kernel

private theorem ok_root_8_10_3_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.l.r T5_3.l.l suffix11574 = some suffix11607 := by decide +kernel

private theorem ok_root_8_10_3_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.l.r T5_3.l.r suffix11607 = some suffix11640 := by decide +kernel

private theorem ok_root_8_10_3_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.l.l T5_3.l.l suffix11640 = some suffix11673 := by decide +kernel

private theorem ok_root_8_10_3_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.l.l T5_3.l.r suffix11673 = some suffix11703 := by decide +kernel

private theorem ok_root_8_10_3_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.l.r T5_3.l.l suffix11703 = some suffix11736 := by decide +kernel

private theorem ok_root_8_10_3_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.l.r T5_3.l.r suffix11736 = some suffix11767 := by decide +kernel

private theorem ok_root_8_10_3_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.l.l T5_3.l.l suffix11767 = some suffix11800 := by decide +kernel

private theorem ok_root_8_10_3_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.l.l T5_3.l.r suffix11800 = some suffix11833 := by decide +kernel

private theorem ok_root_8_10_3_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.l.r T5_3.l.l suffix11833 = some suffix11866 := by decide +kernel

private theorem ok_root_8_10_3_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.l.r T5_3.l.r suffix11866 = some suffix11899 := by decide +kernel

private theorem ok_root_8_10_3_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.l T5_3.l.l suffix11899 = some suffix11929 := by decide +kernel

private theorem ok_root_8_10_3_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.l T5_3.l.r suffix11929 = some suffix11956 := by decide +kernel

private theorem ok_root_8_10_3_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.r T5_3.l.l suffix11956 = some suffix11987 := by decide +kernel

private theorem ok_root_8_10_3_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.r T5_3.l.r suffix11987 = some suffix12019 := by decide +kernel

private theorem ok_root_8_10_3_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.l T5_3.l.l suffix12019 = some suffix12052 := by decide +kernel

private theorem ok_root_8_10_3_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.l T5_3.l.r suffix12052 = some suffix12085 := by decide +kernel

private theorem ok_root_8_10_3_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.r T5_3.l.l suffix12085 = some suffix12118 := by decide +kernel

private theorem ok_root_8_10_3_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.r T5_3.l.r suffix12118 = some suffix12151 := by decide +kernel

private theorem ok_root_8_10_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_10.l T5_3.l suffix11111 = some suffix12151 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_8.r T4_10.l T5_3.l suffix11112 = some suffix12151
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11640)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11376)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11145)
            · exact ok_root_8_10_3_b28_b0
            · exact ok_root_8_10_3_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11211)
            · exact ok_root_8_10_3_b28_b2
            · exact ok_root_8_10_3_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11277)
            · exact ok_root_8_10_3_b28_b4
            · exact ok_root_8_10_3_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11343)
            · exact ok_root_8_10_3_b28_b6
            · exact ok_root_8_10_3_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11409)
            · exact ok_root_8_10_3_b28_b8
            · exact ok_root_8_10_3_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11475)
            · exact ok_root_8_10_3_b28_b10
            · exact ok_root_8_10_3_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11541)
            · exact ok_root_8_10_3_b28_b12
            · exact ok_root_8_10_3_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11607)
            · exact ok_root_8_10_3_b28_b14
            · exact ok_root_8_10_3_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11899)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11767)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11673)
            · exact ok_root_8_10_3_b28_b16
            · exact ok_root_8_10_3_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11736)
            · exact ok_root_8_10_3_b28_b18
            · exact ok_root_8_10_3_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
            · exact ok_root_8_10_3_b28_b20
            · exact ok_root_8_10_3_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11866)
            · exact ok_root_8_10_3_b28_b22
            · exact ok_root_8_10_3_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11929)
            · exact ok_root_8_10_3_b28_b24
            · exact ok_root_8_10_3_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11987)
            · exact ok_root_8_10_3_b28_b26
            · exact ok_root_8_10_3_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12052)
            · exact ok_root_8_10_3_b28_b28
            · exact ok_root_8_10_3_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12118)
            · exact ok_root_8_10_3_b28_b30
            · exact ok_root_8_10_3_b28_b31

private theorem ok_root_8_10_3_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.l.l T5_3.r.l suffix12152 = some suffix12174 := by decide +kernel

private theorem ok_root_8_10_3_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.l.l T5_3.r.r suffix12174 = some suffix12174 := by decide +kernel

private theorem ok_root_8_10_3_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.l.r T5_3.r.l suffix12174 = some suffix12192 := by decide +kernel

private theorem ok_root_8_10_3_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.l.r T5_3.r.r suffix12192 = some suffix12192 := by decide +kernel

private theorem ok_root_8_10_3_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.l.l T5_3.r.l suffix12192 = some suffix12225 := by decide +kernel

private theorem ok_root_8_10_3_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.l.l T5_3.r.r suffix12225 = some suffix12226 := by decide +kernel

private theorem ok_root_8_10_3_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.l.r T5_3.r.l suffix12226 = some suffix12259 := by decide +kernel

private theorem ok_root_8_10_3_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.l.r T5_3.r.r suffix12259 = some suffix12260 := by decide +kernel

private theorem ok_root_8_10_3_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.l.l T5_3.r.l suffix12260 = some suffix12282 := by decide +kernel

private theorem ok_root_8_10_3_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.l.l T5_3.r.r suffix12282 = some suffix12283 := by decide +kernel

private theorem ok_root_8_10_3_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.l.r T5_3.r.l suffix12283 = some suffix12306 := by decide +kernel

private theorem ok_root_8_10_3_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.l.r T5_3.r.r suffix12306 = some suffix12307 := by decide +kernel

private theorem ok_root_8_10_3_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.l.l T5_3.r.l suffix12307 = some suffix12340 := by decide +kernel

private theorem ok_root_8_10_3_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.l.l T5_3.r.r suffix12340 = some suffix12341 := by decide +kernel

private theorem ok_root_8_10_3_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.l.r T5_3.r.l suffix12341 = some suffix12374 := by decide +kernel

private theorem ok_root_8_10_3_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.l.r T5_3.r.r suffix12374 = some suffix12375 := by decide +kernel

private theorem ok_root_8_10_3_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.l.l T5_3.r.l suffix12375 = some suffix12376 := by decide +kernel

private theorem ok_root_8_10_3_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.l.l T5_3.r.r suffix12376 = some suffix12376 := by decide +kernel

private theorem ok_root_8_10_3_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.l.r T5_3.r.l suffix12376 = some suffix12386 := by decide +kernel

private theorem ok_root_8_10_3_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.l.r T5_3.r.r suffix12386 = some suffix12386 := by decide +kernel

private theorem ok_root_8_10_3_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.l.l T5_3.r.l suffix12386 = some suffix12413 := by decide +kernel

private theorem ok_root_8_10_3_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.l.l T5_3.r.r suffix12413 = some suffix12414 := by decide +kernel

private theorem ok_root_8_10_3_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.l.r T5_3.r.l suffix12414 = some suffix12445 := by decide +kernel

private theorem ok_root_8_10_3_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.l.r T5_3.r.r suffix12445 = some suffix12446 := by decide +kernel

private theorem ok_root_8_10_3_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.l T5_3.r.l suffix12446 = some suffix12453 := by decide +kernel

private theorem ok_root_8_10_3_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.l T5_3.r.r suffix12453 = some suffix12453 := by decide +kernel

private theorem ok_root_8_10_3_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.r T5_3.r.l suffix12453 = some suffix12469 := by decide +kernel

private theorem ok_root_8_10_3_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.r T5_3.r.r suffix12469 = some suffix12470 := by decide +kernel

private theorem ok_root_8_10_3_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.l T5_3.r.l suffix12470 = some suffix12495 := by decide +kernel

private theorem ok_root_8_10_3_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.l T5_3.r.r suffix12495 = some suffix12496 := by decide +kernel

private theorem ok_root_8_10_3_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.r T5_3.r.l suffix12496 = some suffix12529 := by decide +kernel

private theorem ok_root_8_10_3_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.r T5_3.r.r suffix12529 = some suffix12530 := by decide +kernel

private theorem ok_root_8_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_10.l T5_3.r suffix12151 = some suffix12530 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_8.r T4_10.l T5_3.r suffix12152 = some suffix12530
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12375)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12260)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12192)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12174)
            · exact ok_root_8_10_3_b29_b0
            · exact ok_root_8_10_3_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12192)
            · exact ok_root_8_10_3_b29_b2
            · exact ok_root_8_10_3_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12225)
            · exact ok_root_8_10_3_b29_b4
            · exact ok_root_8_10_3_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12259)
            · exact ok_root_8_10_3_b29_b6
            · exact ok_root_8_10_3_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12307)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12282)
            · exact ok_root_8_10_3_b29_b8
            · exact ok_root_8_10_3_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12306)
            · exact ok_root_8_10_3_b29_b10
            · exact ok_root_8_10_3_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12340)
            · exact ok_root_8_10_3_b29_b12
            · exact ok_root_8_10_3_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12374)
            · exact ok_root_8_10_3_b29_b14
            · exact ok_root_8_10_3_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12446)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12386)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12376)
            · exact ok_root_8_10_3_b29_b16
            · exact ok_root_8_10_3_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12386)
            · exact ok_root_8_10_3_b29_b18
            · exact ok_root_8_10_3_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12413)
            · exact ok_root_8_10_3_b29_b20
            · exact ok_root_8_10_3_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12445)
            · exact ok_root_8_10_3_b29_b22
            · exact ok_root_8_10_3_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12453)
            · exact ok_root_8_10_3_b29_b24
            · exact ok_root_8_10_3_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12469)
            · exact ok_root_8_10_3_b29_b26
            · exact ok_root_8_10_3_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12495)
            · exact ok_root_8_10_3_b29_b28
            · exact ok_root_8_10_3_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12529)
            · exact ok_root_8_10_3_b29_b30
            · exact ok_root_8_10_3_b29_b31

private theorem ok_root_8_10_3_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.r.l T5_3.l.l suffix12531 = some suffix12559 := by decide +kernel

private theorem ok_root_8_10_3_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.r.l T5_3.l.r suffix12559 = some suffix12581 := by decide +kernel

private theorem ok_root_8_10_3_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.r.r T5_3.l.l suffix12581 = some suffix12582 := by decide +kernel

private theorem ok_root_8_10_3_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_8.r.l T4_10.r.r T5_3.l.r suffix12582 = some suffix12583 := by decide +kernel

private theorem ok_root_8_10_3_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.r.l T5_3.l.l suffix12583 = some suffix12616 := by decide +kernel

private theorem ok_root_8_10_3_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.r.l T5_3.l.r suffix12616 = some suffix12649 := by decide +kernel

private theorem ok_root_8_10_3_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.r.r T5_3.l.l suffix12649 = some suffix12650 := by decide +kernel

private theorem ok_root_8_10_3_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_8.r.r T4_10.r.r T5_3.l.r suffix12650 = some suffix12651 := by decide +kernel

private theorem ok_root_8_10_3_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.r.l T5_3.l.l suffix12651 = some suffix12652 := by decide +kernel

private theorem ok_root_8_10_3_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.r.l T5_3.l.r suffix12652 = some suffix12669 := by decide +kernel

private theorem ok_root_8_10_3_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.r.r T5_3.l.l suffix12669 = some suffix12669 := by decide +kernel

private theorem ok_root_8_10_3_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_8.r.l T4_10.r.r T5_3.l.r suffix12669 = some suffix12670 := by decide +kernel

private theorem ok_root_8_10_3_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.r.l T5_3.l.l suffix12670 = some suffix12699 := by decide +kernel

private theorem ok_root_8_10_3_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.r.l T5_3.l.r suffix12699 = some suffix12732 := by decide +kernel

private theorem ok_root_8_10_3_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.r.r T5_3.l.l suffix12732 = some suffix12733 := by decide +kernel

private theorem ok_root_8_10_3_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_8.r.r T4_10.r.r T5_3.l.r suffix12733 = some suffix12734 := by decide +kernel

private theorem ok_root_8_10_3_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.r.l T5_3.l.l suffix12734 = some suffix12762 := by decide +kernel

private theorem ok_root_8_10_3_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.r.l T5_3.l.r suffix12762 = some suffix12781 := by decide +kernel

private theorem ok_root_8_10_3_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.r.r T5_3.l.l suffix12781 = some suffix12782 := by decide +kernel

private theorem ok_root_8_10_3_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_8.r.l T4_10.r.r T5_3.l.r suffix12782 = some suffix12783 := by decide +kernel

private theorem ok_root_8_10_3_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.r.l T5_3.l.l suffix12783 = some suffix12816 := by decide +kernel

private theorem ok_root_8_10_3_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.r.l T5_3.l.r suffix12816 = some suffix12849 := by decide +kernel

private theorem ok_root_8_10_3_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.r.r T5_3.l.l suffix12849 = some suffix12850 := by decide +kernel

private theorem ok_root_8_10_3_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_8.r.r T4_10.r.r T5_3.l.r suffix12850 = some suffix12867 := by decide +kernel

private theorem ok_root_8_10_3_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.r.l T5_3.l.l suffix12867 = some suffix12881 := by decide +kernel

private theorem ok_root_8_10_3_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.r.l T5_3.l.r suffix12881 = some suffix12900 := by decide +kernel

private theorem ok_root_8_10_3_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.r.r T5_3.l.l suffix12900 = some suffix12901 := by decide +kernel

private theorem ok_root_8_10_3_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.r.r T5_3.l.r suffix12901 = some suffix12902 := by decide +kernel

private theorem ok_root_8_10_3_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.r.l T5_3.l.l suffix12902 = some suffix12932 := by decide +kernel

private theorem ok_root_8_10_3_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.r.l T5_3.l.r suffix12932 = some suffix12965 := by decide +kernel

private theorem ok_root_8_10_3_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.r.r T5_3.l.l suffix12965 = some suffix12966 := by decide +kernel

private theorem ok_root_8_10_3_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.r.r T5_3.l.r suffix12966 = some suffix12984 := by decide +kernel

private theorem ok_root_8_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_10.r T5_3.l suffix12530 = some suffix12984 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_8.r T4_10.r T5_3.l suffix12531 = some suffix12984
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12734)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12651)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12559)
            · exact ok_root_8_10_3_b30_b0
            · exact ok_root_8_10_3_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12582)
            · exact ok_root_8_10_3_b30_b2
            · exact ok_root_8_10_3_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12616)
            · exact ok_root_8_10_3_b30_b4
            · exact ok_root_8_10_3_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12650)
            · exact ok_root_8_10_3_b30_b6
            · exact ok_root_8_10_3_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12652)
            · exact ok_root_8_10_3_b30_b8
            · exact ok_root_8_10_3_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12669)
            · exact ok_root_8_10_3_b30_b10
            · exact ok_root_8_10_3_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12699)
            · exact ok_root_8_10_3_b30_b12
            · exact ok_root_8_10_3_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12733)
            · exact ok_root_8_10_3_b30_b14
            · exact ok_root_8_10_3_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12867)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12783)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12781)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12762)
            · exact ok_root_8_10_3_b30_b16
            · exact ok_root_8_10_3_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12782)
            · exact ok_root_8_10_3_b30_b18
            · exact ok_root_8_10_3_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12816)
            · exact ok_root_8_10_3_b30_b20
            · exact ok_root_8_10_3_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12850)
            · exact ok_root_8_10_3_b30_b22
            · exact ok_root_8_10_3_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12881)
            · exact ok_root_8_10_3_b30_b24
            · exact ok_root_8_10_3_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12901)
            · exact ok_root_8_10_3_b30_b26
            · exact ok_root_8_10_3_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12932)
            · exact ok_root_8_10_3_b30_b28
            · exact ok_root_8_10_3_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12966)
            · exact ok_root_8_10_3_b30_b30
            · exact ok_root_8_10_3_b30_b31

private theorem ok_root_8_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_10.r T5_3.r suffix12984 = some suffix13079 := by decide +kernel

private theorem ok_root_8_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_10.v).add T5_3.v) T1_2 T2_1 T3_8 T4_10 T5_3 suffix8664 = some suffix13079 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_8 T4_10 T5_3 suffix8665 = some suffix13079
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9105)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8764)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8762)
            · exact ok_root_8_10_3_b0
            · exact ok_root_8_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8764)
            · exact ok_root_8_10_3_b2
            · exact ok_root_8_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9090)
            · exact ok_root_8_10_3_b4
            · exact ok_root_8_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9104)
            · exact ok_root_8_10_3_b6
            · exact ok_root_8_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9257)
            · exact ok_root_8_10_3_b8
            · exact ok_root_8_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9264)
            · exact ok_root_8_10_3_b10
            · exact ok_root_8_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9917)
            · exact ok_root_8_10_3_b12
            · exact ok_root_8_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10068)
            · exact ok_root_8_10_3_b14
            · exact ok_root_8_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10922)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10180)
            · exact ok_root_8_10_3_b16
            · exact ok_root_8_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10185)
            · exact ok_root_8_10_3_b18
            · exact ok_root_8_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10757)
            · exact ok_root_8_10_3_b20
            · exact ok_root_8_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10919)
            · exact ok_root_8_10_3_b22
            · exact ok_root_8_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11111)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11097)
            · exact ok_root_8_10_3_b24
            · exact ok_root_8_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11110)
            · exact ok_root_8_10_3_b26
            · exact ok_root_8_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12151)
            · exact ok_root_8_10_3_b28
            · exact ok_root_8_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12984)
            · exact ok_root_8_10_3_b30
            · exact ok_root_8_10_3_b31

private theorem ok_root_8_10_4 : run_root_8_10 T5_4 suffix13079 = some suffix13083 := by decide +kernel

private theorem ok_root_8_10_5 : run_root_8_10 T5_5 suffix13083 = some suffix13083 := by decide +kernel

private theorem ok_root_8_10_6 : run_root_8_10 T5_6 suffix13083 = some suffix13083 := by decide +kernel

private theorem ok_root_8_10_7 : run_root_8_10 T5_7 suffix13083 = some suffix13083 := by decide +kernel

private theorem ok_root_8_10_8 : run_root_8_10 T5_8 suffix13083 = some suffix13083 := by decide +kernel

private theorem ok_root_8_10_9 : run_root_8_10 T5_9 suffix13083 = some suffix13083 := by decide +kernel

private theorem ok_root_8_10_10 : run_root_8_10 T5_10 suffix13083 = some suffix13083 := by decide +kernel

private theorem ok_root_8_10_11 : run_root_8_10 T5_11 suffix13083 = some suffix13083 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix6724 = some suffix13083 := by
  have h12 : allH [] run_root_8_10 suffix13083 = some suffix13083 := rfl
  have h11 := prepend (f := run_root_8_10) ok_root_8_10_11 h12
  have h10 := prepend (f := run_root_8_10) ok_root_8_10_10 h11
  have h9 := prepend (f := run_root_8_10) ok_root_8_10_9 h10
  have h8 := prepend (f := run_root_8_10) ok_root_8_10_8 h9
  have h7 := prepend (f := run_root_8_10) ok_root_8_10_7 h8
  have h6 := prepend (f := run_root_8_10) ok_root_8_10_6 h7
  have h5 := prepend (f := run_root_8_10) ok_root_8_10_5 h6
  have h4 := prepend (f := run_root_8_10) ok_root_8_10_4 h5
  have h3 := prepend (f := run_root_8_10) ok_root_8_10_3 h4
  have h2 := prepend (f := run_root_8_10) ok_root_8_10_2 h3
  have h1 := prepend (f := run_root_8_10) ok_root_8_10_1 h2
  have h0 := prepend (f := run_root_8_10) ok_root_8_10_0 h1
  exact h0

private theorem ok_root_8_11 : run_root_8 T4_11 suffix13083 = some suffix13093 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix3102 = some suffix13093 := by
  have h12 : allH [] run_root_8 suffix13093 = some suffix13093 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_1.v).add T3_9.v).add v.v) T1_2 T2_1 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix13093 = some suffix13095 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix13095 = some suffix13097 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix13097 = some suffix13099 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix13099 = some suffix13107 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix13107 = some suffix13121 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix13121 = some suffix13126 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix13126 = some suffix13126 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix13126 = some suffix13126 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix13126 = some suffix13126 := by decide +kernel

private noncomputable def run_root_9_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_9.v).add T4_9.v).add v.v) T1_2 T2_1 T3_9 T4_9 v

private theorem ok_root_9_9_0 : run_root_9_9 T5_0 suffix13126 = some suffix13126 := by decide +kernel

private theorem ok_root_9_9_1 : run_root_9_9 T5_1 suffix13126 = some suffix13126 := by decide +kernel

private theorem ok_root_9_9_2 : run_root_9_9 T5_2 suffix13126 = some suffix13205 := by decide +kernel

private theorem ok_root_9_9_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.l T4_9.l T5_3.l suffix13206 = some suffix13206 := by decide +kernel

private theorem ok_root_9_9_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.l T4_9.l T5_3.r suffix13206 = some suffix13206 := by decide +kernel

private theorem ok_root_9_9_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.l T4_9.r T5_3.l suffix13206 = some suffix13251 := by decide +kernel

private theorem ok_root_9_9_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.l T4_9.r T5_3.r suffix13251 = some suffix13253 := by decide +kernel

private theorem ok_root_9_9_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.r T4_9.l T5_3.l suffix13253 = some suffix13253 := by decide +kernel

private theorem ok_root_9_9_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.r T4_9.l T5_3.r suffix13253 = some suffix13253 := by decide +kernel

private theorem ok_root_9_9_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.r T4_9.r T5_3.l suffix13253 = some suffix13253 := by decide +kernel

private theorem ok_root_9_9_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.r T4_9.r T5_3.r suffix13253 = some suffix13253 := by decide +kernel

private theorem ok_root_9_9_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.l T4_9.l T5_3.l suffix13253 = some suffix13254 := by decide +kernel

private theorem ok_root_9_9_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.l T4_9.l T5_3.r suffix13254 = some suffix13254 := by decide +kernel

private theorem ok_root_9_9_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.l T4_9.r T5_3.l suffix13254 = some suffix13383 := by decide +kernel

private theorem ok_root_9_9_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.l T4_9.r T5_3.r suffix13383 = some suffix13397 := by decide +kernel

private theorem ok_root_9_9_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.r T4_9.l T5_3.l suffix13397 = some suffix13397 := by decide +kernel

private theorem ok_root_9_9_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.r T4_9.l T5_3.r suffix13397 = some suffix13397 := by decide +kernel

private theorem ok_root_9_9_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.r T4_9.r T5_3.l suffix13397 = some suffix13398 := by decide +kernel

private theorem ok_root_9_9_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.r T4_9.r T5_3.r suffix13398 = some suffix13399 := by decide +kernel

private theorem ok_root_9_9_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.l T4_9.l T5_3.l suffix13399 = some suffix13399 := by decide +kernel

private theorem ok_root_9_9_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.l T4_9.l T5_3.r suffix13399 = some suffix13399 := by decide +kernel

private theorem ok_root_9_9_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.l T4_9.r T5_3.l suffix13399 = some suffix13435 := by decide +kernel

private theorem ok_root_9_9_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.l T4_9.r T5_3.r suffix13435 = some suffix13436 := by decide +kernel

private theorem ok_root_9_9_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.r T4_9.l T5_3.l suffix13436 = some suffix13436 := by decide +kernel

private theorem ok_root_9_9_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.r T4_9.l T5_3.r suffix13436 = some suffix13436 := by decide +kernel

private theorem ok_root_9_9_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.r T4_9.r T5_3.l suffix13436 = some suffix13437 := by decide +kernel

private theorem ok_root_9_9_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.r T4_9.r T5_3.r suffix13437 = some suffix13437 := by decide +kernel

private theorem ok_root_9_9_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.l T4_9.l T5_3.l suffix13437 = some suffix13437 := by decide +kernel

private theorem ok_root_9_9_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.l T4_9.l T5_3.r suffix13437 = some suffix13437 := by decide +kernel

private theorem ok_root_9_9_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.l T4_9.r T5_3.l suffix13437 = some suffix13581 := by decide +kernel

private theorem ok_root_9_9_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.l T4_9.r T5_3.r suffix13581 = some suffix13596 := by decide +kernel

private theorem ok_root_9_9_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.r T4_9.l T5_3.l suffix13596 = some suffix13596 := by decide +kernel

private theorem ok_root_9_9_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.r T4_9.l T5_3.r suffix13596 = some suffix13596 := by decide +kernel

private theorem ok_root_9_9_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.r T4_9.r T5_3.l suffix13596 = some suffix13597 := by decide +kernel

private theorem ok_root_9_9_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.r T4_9.r T5_3.r suffix13597 = some suffix13598 := by decide +kernel

private theorem ok_root_9_9_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_9.v).add T4_9.v).add T5_3.v) T1_2 T2_1 T3_9 T4_9 T5_3 suffix13205 = some suffix13598 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_9 T4_9 T5_3 suffix13206 = some suffix13598
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13399)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13206)
            · exact ok_root_9_9_3_b0
            · exact ok_root_9_9_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13251)
            · exact ok_root_9_9_3_b2
            · exact ok_root_9_9_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
            · exact ok_root_9_9_3_b4
            · exact ok_root_9_9_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
            · exact ok_root_9_9_3_b6
            · exact ok_root_9_9_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13397)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13254)
            · exact ok_root_9_9_3_b8
            · exact ok_root_9_9_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13383)
            · exact ok_root_9_9_3_b10
            · exact ok_root_9_9_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13397)
            · exact ok_root_9_9_3_b12
            · exact ok_root_9_9_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13398)
            · exact ok_root_9_9_3_b14
            · exact ok_root_9_9_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13437)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13399)
            · exact ok_root_9_9_3_b16
            · exact ok_root_9_9_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13435)
            · exact ok_root_9_9_3_b18
            · exact ok_root_9_9_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13436)
            · exact ok_root_9_9_3_b20
            · exact ok_root_9_9_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13437)
            · exact ok_root_9_9_3_b22
            · exact ok_root_9_9_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13437)
            · exact ok_root_9_9_3_b24
            · exact ok_root_9_9_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13581)
            · exact ok_root_9_9_3_b26
            · exact ok_root_9_9_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13596)
            · exact ok_root_9_9_3_b28
            · exact ok_root_9_9_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13597)
            · exact ok_root_9_9_3_b30
            · exact ok_root_9_9_3_b31

private theorem ok_root_9_9_4 : run_root_9_9 T5_4 suffix13598 = some suffix13601 := by decide +kernel

private theorem ok_root_9_9_5 : run_root_9_9 T5_5 suffix13601 = some suffix13602 := by decide +kernel

private theorem ok_root_9_9_6 : run_root_9_9 T5_6 suffix13602 = some suffix13602 := by decide +kernel

private theorem ok_root_9_9_7 : run_root_9_9 T5_7 suffix13602 = some suffix13602 := by decide +kernel

private theorem ok_root_9_9_8 : run_root_9_9 T5_8 suffix13602 = some suffix13602 := by decide +kernel

private theorem ok_root_9_9_9 : run_root_9_9 T5_9 suffix13602 = some suffix13602 := by decide +kernel

private theorem ok_root_9_9_10 : run_root_9_9 T5_10 suffix13602 = some suffix13602 := by decide +kernel

private theorem ok_root_9_9_11 : run_root_9_9 T5_11 suffix13602 = some suffix13602 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix13126 = some suffix13602 := by
  have h12 : allH [] run_root_9_9 suffix13602 = some suffix13602 := rfl
  have h11 := prepend (f := run_root_9_9) ok_root_9_9_11 h12
  have h10 := prepend (f := run_root_9_9) ok_root_9_9_10 h11
  have h9 := prepend (f := run_root_9_9) ok_root_9_9_9 h10
  have h8 := prepend (f := run_root_9_9) ok_root_9_9_8 h9
  have h7 := prepend (f := run_root_9_9) ok_root_9_9_7 h8
  have h6 := prepend (f := run_root_9_9) ok_root_9_9_6 h7
  have h5 := prepend (f := run_root_9_9) ok_root_9_9_5 h6
  have h4 := prepend (f := run_root_9_9) ok_root_9_9_4 h5
  have h3 := prepend (f := run_root_9_9) ok_root_9_9_3 h4
  have h2 := prepend (f := run_root_9_9) ok_root_9_9_2 h3
  have h1 := prepend (f := run_root_9_9) ok_root_9_9_1 h2
  have h0 := prepend (f := run_root_9_9) ok_root_9_9_0 h1
  exact h0

private noncomputable def run_root_9_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_9.v).add T4_10.v).add v.v) T1_2 T2_1 T3_9 T4_10 v

private theorem ok_root_9_10_0 : run_root_9_10 T5_0 suffix13602 = some suffix13602 := by decide +kernel

private theorem ok_root_9_10_1 : run_root_9_10 T5_1 suffix13602 = some suffix13602 := by decide +kernel

private theorem ok_root_9_10_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_9.l T4_10.l T5_2.l suffix13603 = some suffix13603 := by decide +kernel

private theorem ok_root_9_10_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_9.l T4_10.l T5_2.r suffix13603 = some suffix13641 := by decide +kernel

private theorem ok_root_9_10_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_9.l T4_10.r T5_2.l suffix13641 = some suffix13641 := by decide +kernel

private theorem ok_root_9_10_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_9.l T4_10.r T5_2.r suffix13641 = some suffix13642 := by decide +kernel

private theorem ok_root_9_10_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_9.r T4_10.l T5_2.l suffix13642 = some suffix13642 := by decide +kernel

private theorem ok_root_9_10_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_9.r T4_10.l T5_2.r suffix13642 = some suffix13642 := by decide +kernel

private theorem ok_root_9_10_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_9.r T4_10.r T5_2.l suffix13642 = some suffix13642 := by decide +kernel

private theorem ok_root_9_10_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_9.r T4_10.r T5_2.r suffix13642 = some suffix13642 := by decide +kernel

private theorem ok_root_9_10_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_9.l T4_10.l T5_2.l suffix13642 = some suffix13642 := by decide +kernel

private theorem ok_root_9_10_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_9.l T4_10.l T5_2.r suffix13642 = some suffix13681 := by decide +kernel

private theorem ok_root_9_10_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_9.l T4_10.r T5_2.l suffix13681 = some suffix13681 := by decide +kernel

private theorem ok_root_9_10_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_9.l T4_10.r T5_2.r suffix13681 = some suffix13682 := by decide +kernel

private theorem ok_root_9_10_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_9.r T4_10.l T5_2.l suffix13682 = some suffix13682 := by decide +kernel

private theorem ok_root_9_10_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_9.r T4_10.l T5_2.r suffix13682 = some suffix13682 := by decide +kernel

private theorem ok_root_9_10_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_9.r T4_10.r T5_2.l suffix13682 = some suffix13682 := by decide +kernel

private theorem ok_root_9_10_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_9.r T4_10.r T5_2.r suffix13682 = some suffix13682 := by decide +kernel

private theorem ok_root_9_10_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_9.l T4_10.l T5_2.l suffix13682 = some suffix13683 := by decide +kernel

private theorem ok_root_9_10_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_9.l T4_10.l T5_2.r suffix13683 = some suffix13825 := by decide +kernel

private theorem ok_root_9_10_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_9.l T4_10.r T5_2.l suffix13825 = some suffix13825 := by decide +kernel

private theorem ok_root_9_10_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_9.l T4_10.r T5_2.r suffix13825 = some suffix13838 := by decide +kernel

private theorem ok_root_9_10_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_9.r T4_10.l T5_2.l suffix13838 = some suffix13838 := by decide +kernel

private theorem ok_root_9_10_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_9.r T4_10.l T5_2.r suffix13838 = some suffix13839 := by decide +kernel

private theorem ok_root_9_10_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_9.r T4_10.r T5_2.l suffix13839 = some suffix13839 := by decide +kernel

private theorem ok_root_9_10_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_9.r T4_10.r T5_2.r suffix13839 = some suffix13839 := by decide +kernel

private theorem ok_root_9_10_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_9.l T4_10.l T5_2.l suffix13839 = some suffix13839 := by decide +kernel

private theorem ok_root_9_10_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_9.l T4_10.l T5_2.r suffix13839 = some suffix13987 := by decide +kernel

private theorem ok_root_9_10_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_9.l T4_10.r T5_2.l suffix13987 = some suffix13987 := by decide +kernel

private theorem ok_root_9_10_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_9.l T4_10.r T5_2.r suffix13987 = some suffix13997 := by decide +kernel

private theorem ok_root_9_10_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_9.r T4_10.l T5_2.l suffix13997 = some suffix13997 := by decide +kernel

private theorem ok_root_9_10_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_9.r T4_10.l T5_2.r suffix13997 = some suffix13998 := by decide +kernel

private theorem ok_root_9_10_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_9.r T4_10.r T5_2.l suffix13998 = some suffix13998 := by decide +kernel

private theorem ok_root_9_10_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_9.r T4_10.r T5_2.r suffix13998 = some suffix13999 := by decide +kernel

private theorem ok_root_9_10_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_9.v).add T4_10.v).add T5_2.v) T1_2 T2_1 T3_9 T4_10 T5_2 suffix13602 = some suffix13999 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_9 T4_10 T5_2 suffix13603 = some suffix13999
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13682)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13603)
            · exact ok_root_9_10_2_b0
            · exact ok_root_9_10_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13641)
            · exact ok_root_9_10_2_b2
            · exact ok_root_9_10_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
            · exact ok_root_9_10_2_b4
            · exact ok_root_9_10_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
            · exact ok_root_9_10_2_b6
            · exact ok_root_9_10_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
            · exact ok_root_9_10_2_b8
            · exact ok_root_9_10_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13681)
            · exact ok_root_9_10_2_b10
            · exact ok_root_9_10_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13682)
            · exact ok_root_9_10_2_b12
            · exact ok_root_9_10_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13682)
            · exact ok_root_9_10_2_b14
            · exact ok_root_9_10_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13839)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13838)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13683)
            · exact ok_root_9_10_2_b16
            · exact ok_root_9_10_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13825)
            · exact ok_root_9_10_2_b18
            · exact ok_root_9_10_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13838)
            · exact ok_root_9_10_2_b20
            · exact ok_root_9_10_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13839)
            · exact ok_root_9_10_2_b22
            · exact ok_root_9_10_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13839)
            · exact ok_root_9_10_2_b24
            · exact ok_root_9_10_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13987)
            · exact ok_root_9_10_2_b26
            · exact ok_root_9_10_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13997)
            · exact ok_root_9_10_2_b28
            · exact ok_root_9_10_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13998)
            · exact ok_root_9_10_2_b30
            · exact ok_root_9_10_2_b31

private theorem ok_root_9_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.l T4_10.l T5_3.l suffix14000 = some suffix14095 := by decide +kernel

private theorem ok_root_9_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.l T4_10.l T5_3.r suffix14095 = some suffix14099 := by decide +kernel

private theorem ok_root_9_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.l T4_10.r T5_3.l suffix14099 = some suffix14102 := by decide +kernel

private theorem ok_root_9_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.l T4_10.r T5_3.r suffix14102 = some suffix14103 := by decide +kernel

private theorem ok_root_9_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.r T4_10.l T5_3.l suffix14103 = some suffix14104 := by decide +kernel

private theorem ok_root_9_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.r T4_10.l T5_3.r suffix14104 = some suffix14104 := by decide +kernel

private theorem ok_root_9_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.r T4_10.r T5_3.l suffix14104 = some suffix14104 := by decide +kernel

private theorem ok_root_9_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.r T4_10.r T5_3.r suffix14104 = some suffix14104 := by decide +kernel

private theorem ok_root_9_10_3_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l suffix14105 = some suffix14106 := by decide +kernel

private theorem ok_root_9_10_3_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r suffix14106 = some suffix14107 := by decide +kernel

private theorem ok_root_9_10_3_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l suffix14107 = some suffix14108 := by decide +kernel

private theorem ok_root_9_10_3_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r suffix14108 = some suffix14109 := by decide +kernel

private theorem ok_root_9_10_3_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l suffix14109 = some suffix14110 := by decide +kernel

private theorem ok_root_9_10_3_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r suffix14110 = some suffix14111 := by decide +kernel

private theorem ok_root_9_10_3_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l suffix14111 = some suffix14111 := by decide +kernel

private theorem ok_root_9_10_3_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.r suffix14111 = some suffix14111 := by decide +kernel

private theorem ok_root_9_10_3_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.l suffix14111 = some suffix14112 := by decide +kernel

private theorem ok_root_9_10_3_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.r suffix14112 = some suffix14113 := by decide +kernel

private theorem ok_root_9_10_3_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.l suffix14113 = some suffix14114 := by decide +kernel

private theorem ok_root_9_10_3_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.r suffix14114 = some suffix14115 := by decide +kernel

private theorem ok_root_9_10_3_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.l suffix14115 = some suffix14115 := by decide +kernel

private theorem ok_root_9_10_3_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.r suffix14115 = some suffix14116 := by decide +kernel

private theorem ok_root_9_10_3_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.l suffix14116 = some suffix14116 := by decide +kernel

private theorem ok_root_9_10_3_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.r suffix14116 = some suffix14116 := by decide +kernel

private theorem ok_root_9_10_3_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l suffix14116 = some suffix14149 := by decide +kernel

private theorem ok_root_9_10_3_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r suffix14149 = some suffix14182 := by decide +kernel

private theorem ok_root_9_10_3_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l suffix14182 = some suffix14213 := by decide +kernel

private theorem ok_root_9_10_3_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r suffix14213 = some suffix14246 := by decide +kernel

private theorem ok_root_9_10_3_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l suffix14246 = some suffix14262 := by decide +kernel

private theorem ok_root_9_10_3_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r suffix14262 = some suffix14285 := by decide +kernel

private theorem ok_root_9_10_3_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l suffix14285 = some suffix14295 := by decide +kernel

private theorem ok_root_9_10_3_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.r suffix14295 = some suffix14313 := by decide +kernel

private theorem ok_root_9_10_3_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.l suffix14313 = some suffix14338 := by decide +kernel

private theorem ok_root_9_10_3_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.r suffix14338 = some suffix14371 := by decide +kernel

private theorem ok_root_9_10_3_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.l suffix14371 = some suffix14398 := by decide +kernel

private theorem ok_root_9_10_3_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.r suffix14398 = some suffix14431 := by decide +kernel

private theorem ok_root_9_10_3_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.l suffix14431 = some suffix14438 := by decide +kernel

private theorem ok_root_9_10_3_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.r suffix14438 = some suffix14460 := by decide +kernel

private theorem ok_root_9_10_3_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.l suffix14460 = some suffix14461 := by decide +kernel

private theorem ok_root_9_10_3_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.r suffix14461 = some suffix14483 := by decide +kernel

private theorem ok_root_9_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.l T4_10.l T5_3.l suffix14104 = some suffix14483 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_1.r T3_9.l T4_10.l T5_3.l suffix14105 = some suffix14483
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14116)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14111)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14106)
            · exact ok_root_9_10_3_b8_b0
            · exact ok_root_9_10_3_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14108)
            · exact ok_root_9_10_3_b8_b2
            · exact ok_root_9_10_3_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14110)
            · exact ok_root_9_10_3_b8_b4
            · exact ok_root_9_10_3_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14111)
            · exact ok_root_9_10_3_b8_b6
            · exact ok_root_9_10_3_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14112)
            · exact ok_root_9_10_3_b8_b8
            · exact ok_root_9_10_3_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14114)
            · exact ok_root_9_10_3_b8_b10
            · exact ok_root_9_10_3_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14115)
            · exact ok_root_9_10_3_b8_b12
            · exact ok_root_9_10_3_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14116)
            · exact ok_root_9_10_3_b8_b14
            · exact ok_root_9_10_3_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14313)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14149)
            · exact ok_root_9_10_3_b8_b16
            · exact ok_root_9_10_3_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14213)
            · exact ok_root_9_10_3_b8_b18
            · exact ok_root_9_10_3_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14262)
            · exact ok_root_9_10_3_b8_b20
            · exact ok_root_9_10_3_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14295)
            · exact ok_root_9_10_3_b8_b22
            · exact ok_root_9_10_3_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14338)
            · exact ok_root_9_10_3_b8_b24
            · exact ok_root_9_10_3_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14398)
            · exact ok_root_9_10_3_b8_b26
            · exact ok_root_9_10_3_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14438)
            · exact ok_root_9_10_3_b8_b28
            · exact ok_root_9_10_3_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14461)
            · exact ok_root_9_10_3_b8_b30
            · exact ok_root_9_10_3_b8_b31

private theorem ok_root_9_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.l T4_10.l T5_3.r suffix14483 = some suffix14625 := by decide +kernel

private theorem ok_root_9_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.l T4_10.r T5_3.l suffix14625 = some suffix14633 := by decide +kernel

private theorem ok_root_9_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.l T4_10.r T5_3.r suffix14633 = some suffix14640 := by decide +kernel

private theorem ok_root_9_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.r T4_10.l T5_3.l suffix14640 = some suffix14645 := by decide +kernel

private theorem ok_root_9_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.r T4_10.l T5_3.r suffix14645 = some suffix14651 := by decide +kernel

private theorem ok_root_9_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.r T4_10.r T5_3.l suffix14651 = some suffix14652 := by decide +kernel

private theorem ok_root_9_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.r T4_10.r T5_3.r suffix14652 = some suffix14653 := by decide +kernel

private theorem ok_root_9_10_3_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_9.l.l T4_10.l.l T5_3.l.l suffix14654 = some suffix14672 := by decide +kernel

private theorem ok_root_9_10_3_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_9.l.l T4_10.l.l T5_3.l.r suffix14672 = some suffix14673 := by decide +kernel

private theorem ok_root_9_10_3_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_9.l.l T4_10.l.r T5_3.l.l suffix14673 = some suffix14690 := by decide +kernel

private theorem ok_root_9_10_3_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_9.l.l T4_10.l.r T5_3.l.r suffix14690 = some suffix14691 := by decide +kernel

private theorem ok_root_9_10_3_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_9.l.r T4_10.l.l T5_3.l.l suffix14691 = some suffix14692 := by decide +kernel

private theorem ok_root_9_10_3_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_9.l.r T4_10.l.l T5_3.l.r suffix14692 = some suffix14693 := by decide +kernel

private theorem ok_root_9_10_3_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.l T3_9.l.r T4_10.l.r T5_3.l.l suffix14693 = some suffix14694 := by decide +kernel

private theorem ok_root_9_10_3_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.l T3_9.l.r T4_10.l.r T5_3.l.r suffix14694 = some suffix14695 := by decide +kernel

private theorem ok_root_9_10_3_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_9.l.l T4_10.l.l T5_3.l.l suffix14695 = some suffix14728 := by decide +kernel

private theorem ok_root_9_10_3_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_9.l.l T4_10.l.l T5_3.l.r suffix14728 = some suffix14761 := by decide +kernel

private theorem ok_root_9_10_3_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_9.l.l T4_10.l.r T5_3.l.l suffix14761 = some suffix14794 := by decide +kernel

private theorem ok_root_9_10_3_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_9.l.l T4_10.l.r T5_3.l.r suffix14794 = some suffix14827 := by decide +kernel

private theorem ok_root_9_10_3_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_9.l.r T4_10.l.l T5_3.l.l suffix14827 = some suffix14846 := by decide +kernel

private theorem ok_root_9_10_3_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_9.l.r T4_10.l.l T5_3.l.r suffix14846 = some suffix14863 := by decide +kernel

private theorem ok_root_9_10_3_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.l.r T3_9.l.r T4_10.l.r T5_3.l.l suffix14863 = some suffix14882 := by decide +kernel

private theorem ok_root_9_10_3_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.l.r T3_9.l.r T4_10.l.r T5_3.l.r suffix14882 = some suffix14904 := by decide +kernel

private theorem ok_root_9_10_3_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_9.l.l T4_10.l.l T5_3.l.l suffix14904 = some suffix14905 := by decide +kernel

private theorem ok_root_9_10_3_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_9.l.l T4_10.l.l T5_3.l.r suffix14905 = some suffix14906 := by decide +kernel

private theorem ok_root_9_10_3_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_9.l.l T4_10.l.r T5_3.l.l suffix14906 = some suffix14907 := by decide +kernel

private theorem ok_root_9_10_3_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_9.l.l T4_10.l.r T5_3.l.r suffix14907 = some suffix14908 := by decide +kernel

private theorem ok_root_9_10_3_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_9.l.r T4_10.l.l T5_3.l.l suffix14908 = some suffix14909 := by decide +kernel

private theorem ok_root_9_10_3_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_9.l.r T4_10.l.l T5_3.l.r suffix14909 = some suffix14909 := by decide +kernel

private theorem ok_root_9_10_3_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.l T3_9.l.r T4_10.l.r T5_3.l.l suffix14909 = some suffix14910 := by decide +kernel

private theorem ok_root_9_10_3_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.l T3_9.l.r T4_10.l.r T5_3.l.r suffix14910 = some suffix14911 := by decide +kernel

private theorem ok_root_9_10_3_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_9.l.l T4_10.l.l T5_3.l.l suffix14911 = some suffix14941 := by decide +kernel

private theorem ok_root_9_10_3_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_9.l.l T4_10.l.l T5_3.l.r suffix14941 = some suffix14970 := by decide +kernel

private theorem ok_root_9_10_3_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_9.l.l T4_10.l.r T5_3.l.l suffix14970 = some suffix15003 := by decide +kernel

private theorem ok_root_9_10_3_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_9.l.l T4_10.l.r T5_3.l.r suffix15003 = some suffix15036 := by decide +kernel

private theorem ok_root_9_10_3_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_9.l.r T4_10.l.l T5_3.l.l suffix15036 = some suffix15050 := by decide +kernel

private theorem ok_root_9_10_3_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_9.l.r T4_10.l.l T5_3.l.r suffix15050 = some suffix15051 := by decide +kernel

private theorem ok_root_9_10_3_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.l.r T3_9.l.r T4_10.l.r T5_3.l.l suffix15051 = some suffix15079 := by decide +kernel

private theorem ok_root_9_10_3_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.l.r T3_9.l.r T4_10.l.r T5_3.l.r suffix15079 = some suffix15107 := by decide +kernel

private theorem ok_root_9_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.l T4_10.l T5_3.l suffix14653 = some suffix15107 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.l T3_9.l T4_10.l T5_3.l suffix14654 = some suffix15107
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14904)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14695)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14672)
            · exact ok_root_9_10_3_b16_b0
            · exact ok_root_9_10_3_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14690)
            · exact ok_root_9_10_3_b16_b2
            · exact ok_root_9_10_3_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14692)
            · exact ok_root_9_10_3_b16_b4
            · exact ok_root_9_10_3_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14694)
            · exact ok_root_9_10_3_b16_b6
            · exact ok_root_9_10_3_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14827)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14728)
            · exact ok_root_9_10_3_b16_b8
            · exact ok_root_9_10_3_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14794)
            · exact ok_root_9_10_3_b16_b10
            · exact ok_root_9_10_3_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14846)
            · exact ok_root_9_10_3_b16_b12
            · exact ok_root_9_10_3_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14882)
            · exact ok_root_9_10_3_b16_b14
            · exact ok_root_9_10_3_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14911)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14905)
            · exact ok_root_9_10_3_b16_b16
            · exact ok_root_9_10_3_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14907)
            · exact ok_root_9_10_3_b16_b18
            · exact ok_root_9_10_3_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14909)
            · exact ok_root_9_10_3_b16_b20
            · exact ok_root_9_10_3_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14910)
            · exact ok_root_9_10_3_b16_b22
            · exact ok_root_9_10_3_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15036)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14941)
            · exact ok_root_9_10_3_b16_b24
            · exact ok_root_9_10_3_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15003)
            · exact ok_root_9_10_3_b16_b26
            · exact ok_root_9_10_3_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15050)
            · exact ok_root_9_10_3_b16_b28
            · exact ok_root_9_10_3_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15079)
            · exact ok_root_9_10_3_b16_b30
            · exact ok_root_9_10_3_b16_b31

private theorem ok_root_9_10_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.l T4_10.l T5_3.r suffix15107 = some suffix15116 := by decide +kernel

private theorem ok_root_9_10_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.l T4_10.r T5_3.l suffix15116 = some suffix15270 := by decide +kernel

private theorem ok_root_9_10_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.l T4_10.r T5_3.r suffix15270 = some suffix15277 := by decide +kernel

private theorem ok_root_9_10_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.r T4_10.l T5_3.l suffix15277 = some suffix15285 := by decide +kernel

private theorem ok_root_9_10_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.r T4_10.l T5_3.r suffix15285 = some suffix15286 := by decide +kernel

private theorem ok_root_9_10_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.r T4_10.r T5_3.l suffix15286 = some suffix15290 := by decide +kernel

private theorem ok_root_9_10_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.r T4_10.r T5_3.r suffix15290 = some suffix15291 := by decide +kernel

private theorem ok_root_9_10_3_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l suffix15292 = some suffix15325 := by decide +kernel

private theorem ok_root_9_10_3_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r suffix15325 = some suffix15358 := by decide +kernel

private theorem ok_root_9_10_3_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l suffix15358 = some suffix15391 := by decide +kernel

private theorem ok_root_9_10_3_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r suffix15391 = some suffix15424 := by decide +kernel

private theorem ok_root_9_10_3_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l suffix15424 = some suffix15456 := by decide +kernel

private theorem ok_root_9_10_3_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r suffix15456 = some suffix15489 := by decide +kernel

private theorem ok_root_9_10_3_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l suffix15489 = some suffix15520 := by decide +kernel

private theorem ok_root_9_10_3_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.r suffix15520 = some suffix15553 := by decide +kernel

private theorem ok_root_9_10_3_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.l suffix15553 = some suffix15586 := by decide +kernel

private theorem ok_root_9_10_3_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.r suffix15586 = some suffix15619 := by decide +kernel

private theorem ok_root_9_10_3_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.l suffix15619 = some suffix15652 := by decide +kernel

private theorem ok_root_9_10_3_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.r suffix15652 = some suffix15685 := by decide +kernel

private theorem ok_root_9_10_3_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.l suffix15685 = some suffix15712 := by decide +kernel

private theorem ok_root_9_10_3_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.r suffix15712 = some suffix15745 := by decide +kernel

private theorem ok_root_9_10_3_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.l suffix15745 = some suffix15775 := by decide +kernel

private theorem ok_root_9_10_3_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.r suffix15775 = some suffix15808 := by decide +kernel

private theorem ok_root_9_10_3_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l suffix15808 = some suffix15841 := by decide +kernel

private theorem ok_root_9_10_3_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r suffix15841 = some suffix15874 := by decide +kernel

private theorem ok_root_9_10_3_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l suffix15874 = some suffix15907 := by decide +kernel

private theorem ok_root_9_10_3_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r suffix15907 = some suffix15940 := by decide +kernel

private theorem ok_root_9_10_3_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l suffix15940 = some suffix15971 := by decide +kernel

private theorem ok_root_9_10_3_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r suffix15971 = some suffix16004 := by decide +kernel

private theorem ok_root_9_10_3_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l suffix16004 = some suffix16037 := by decide +kernel

private theorem ok_root_9_10_3_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.r suffix16037 = some suffix16070 := by decide +kernel

private theorem ok_root_9_10_3_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.l suffix16070 = some suffix16103 := by decide +kernel

private theorem ok_root_9_10_3_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.r suffix16103 = some suffix16136 := by decide +kernel

private theorem ok_root_9_10_3_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.l suffix16136 = some suffix16169 := by decide +kernel

private theorem ok_root_9_10_3_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.r suffix16169 = some suffix16202 := by decide +kernel

private theorem ok_root_9_10_3_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.l suffix16202 = some suffix16232 := by decide +kernel

private theorem ok_root_9_10_3_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.r suffix16232 = some suffix16265 := by decide +kernel

private theorem ok_root_9_10_3_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.l suffix16265 = some suffix16298 := by decide +kernel

private theorem ok_root_9_10_3_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.r suffix16298 = some suffix16331 := by decide +kernel

private theorem ok_root_9_10_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.l T4_10.l T5_3.l suffix15291 = some suffix16331 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_9.l T4_10.l T5_3.l suffix15292 = some suffix16331
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15808)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15553)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15424)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15325)
            · exact ok_root_9_10_3_b24_b0
            · exact ok_root_9_10_3_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15391)
            · exact ok_root_9_10_3_b24_b2
            · exact ok_root_9_10_3_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15456)
            · exact ok_root_9_10_3_b24_b4
            · exact ok_root_9_10_3_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15520)
            · exact ok_root_9_10_3_b24_b6
            · exact ok_root_9_10_3_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15685)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15586)
            · exact ok_root_9_10_3_b24_b8
            · exact ok_root_9_10_3_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15652)
            · exact ok_root_9_10_3_b24_b10
            · exact ok_root_9_10_3_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15712)
            · exact ok_root_9_10_3_b24_b12
            · exact ok_root_9_10_3_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15775)
            · exact ok_root_9_10_3_b24_b14
            · exact ok_root_9_10_3_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16070)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15940)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15841)
            · exact ok_root_9_10_3_b24_b16
            · exact ok_root_9_10_3_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15907)
            · exact ok_root_9_10_3_b24_b18
            · exact ok_root_9_10_3_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15971)
            · exact ok_root_9_10_3_b24_b20
            · exact ok_root_9_10_3_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16037)
            · exact ok_root_9_10_3_b24_b22
            · exact ok_root_9_10_3_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16202)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16103)
            · exact ok_root_9_10_3_b24_b24
            · exact ok_root_9_10_3_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16169)
            · exact ok_root_9_10_3_b24_b26
            · exact ok_root_9_10_3_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16232)
            · exact ok_root_9_10_3_b24_b28
            · exact ok_root_9_10_3_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16298)
            · exact ok_root_9_10_3_b24_b30
            · exact ok_root_9_10_3_b24_b31

private theorem ok_root_9_10_3_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.r.l suffix16332 = some suffix16365 := by decide +kernel

private theorem ok_root_9_10_3_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.r.r suffix16365 = some suffix16366 := by decide +kernel

private theorem ok_root_9_10_3_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.r.l suffix16366 = some suffix16399 := by decide +kernel

private theorem ok_root_9_10_3_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.r.r suffix16399 = some suffix16400 := by decide +kernel

private theorem ok_root_9_10_3_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.r.l suffix16400 = some suffix16429 := by decide +kernel

private theorem ok_root_9_10_3_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.r.r suffix16429 = some suffix16430 := by decide +kernel

private theorem ok_root_9_10_3_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.r.l suffix16430 = some suffix16461 := by decide +kernel

private theorem ok_root_9_10_3_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.r.r suffix16461 = some suffix16462 := by decide +kernel

private theorem ok_root_9_10_3_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.r.l suffix16462 = some suffix16495 := by decide +kernel

private theorem ok_root_9_10_3_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.r.r suffix16495 = some suffix16496 := by decide +kernel

private theorem ok_root_9_10_3_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.r.l suffix16496 = some suffix16529 := by decide +kernel

private theorem ok_root_9_10_3_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.r.r suffix16529 = some suffix16561 := by decide +kernel

private theorem ok_root_9_10_3_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.r.l suffix16561 = some suffix16594 := by decide +kernel

private theorem ok_root_9_10_3_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.r.r suffix16594 = some suffix16595 := by decide +kernel

private theorem ok_root_9_10_3_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.r.l suffix16595 = some suffix16628 := by decide +kernel

private theorem ok_root_9_10_3_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.r.r suffix16628 = some suffix16658 := by decide +kernel

private theorem ok_root_9_10_3_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.r.l suffix16658 = some suffix16689 := by decide +kernel

private theorem ok_root_9_10_3_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.r.r suffix16689 = some suffix16690 := by decide +kernel

private theorem ok_root_9_10_3_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.r.l suffix16690 = some suffix16723 := by decide +kernel

private theorem ok_root_9_10_3_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.r.r suffix16723 = some suffix16724 := by decide +kernel

private theorem ok_root_9_10_3_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.r.l suffix16724 = some suffix16750 := by decide +kernel

private theorem ok_root_9_10_3_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.r.r suffix16750 = some suffix16751 := by decide +kernel

private theorem ok_root_9_10_3_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.r.l suffix16751 = some suffix16784 := by decide +kernel

private theorem ok_root_9_10_3_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.r.r suffix16784 = some suffix16785 := by decide +kernel

private theorem ok_root_9_10_3_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.l.l T5_3.r.l suffix16785 = some suffix16818 := by decide +kernel

private theorem ok_root_9_10_3_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.l.l T5_3.r.r suffix16818 = some suffix16819 := by decide +kernel

private theorem ok_root_9_10_3_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.l.r T5_3.r.l suffix16819 = some suffix16852 := by decide +kernel

private theorem ok_root_9_10_3_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.l.r T5_3.r.r suffix16852 = some suffix16884 := by decide +kernel

private theorem ok_root_9_10_3_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.r.l suffix16884 = some suffix16917 := by decide +kernel

private theorem ok_root_9_10_3_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.r.r suffix16917 = some suffix16918 := by decide +kernel

private theorem ok_root_9_10_3_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.r.l suffix16918 = some suffix16951 := by decide +kernel

private theorem ok_root_9_10_3_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.r.r suffix16951 = some suffix16984 := by decide +kernel

private theorem ok_root_9_10_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.l T4_10.l T5_3.r suffix16331 = some suffix16984 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_9.l T4_10.l T5_3.r suffix16332 = some suffix16984
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16658)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16462)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16365)
            · exact ok_root_9_10_3_b25_b0
            · exact ok_root_9_10_3_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16399)
            · exact ok_root_9_10_3_b25_b2
            · exact ok_root_9_10_3_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16429)
            · exact ok_root_9_10_3_b25_b4
            · exact ok_root_9_10_3_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16461)
            · exact ok_root_9_10_3_b25_b6
            · exact ok_root_9_10_3_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16561)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16495)
            · exact ok_root_9_10_3_b25_b8
            · exact ok_root_9_10_3_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16529)
            · exact ok_root_9_10_3_b25_b10
            · exact ok_root_9_10_3_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16594)
            · exact ok_root_9_10_3_b25_b12
            · exact ok_root_9_10_3_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16628)
            · exact ok_root_9_10_3_b25_b14
            · exact ok_root_9_10_3_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16785)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16689)
            · exact ok_root_9_10_3_b25_b16
            · exact ok_root_9_10_3_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16723)
            · exact ok_root_9_10_3_b25_b18
            · exact ok_root_9_10_3_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16750)
            · exact ok_root_9_10_3_b25_b20
            · exact ok_root_9_10_3_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16784)
            · exact ok_root_9_10_3_b25_b22
            · exact ok_root_9_10_3_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16884)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16818)
            · exact ok_root_9_10_3_b25_b24
            · exact ok_root_9_10_3_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16852)
            · exact ok_root_9_10_3_b25_b26
            · exact ok_root_9_10_3_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16917)
            · exact ok_root_9_10_3_b25_b28
            · exact ok_root_9_10_3_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16951)
            · exact ok_root_9_10_3_b25_b30
            · exact ok_root_9_10_3_b25_b31

private theorem ok_root_9_10_3_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.l suffix16985 = some suffix17017 := by decide +kernel

private theorem ok_root_9_10_3_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.r suffix17017 = some suffix17050 := by decide +kernel

private theorem ok_root_9_10_3_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.l suffix17050 = some suffix17051 := by decide +kernel

private theorem ok_root_9_10_3_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.r suffix17051 = some suffix17052 := by decide +kernel

private theorem ok_root_9_10_3_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.l suffix17052 = some suffix17063 := by decide +kernel

private theorem ok_root_9_10_3_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.r suffix17063 = some suffix17092 := by decide +kernel

private theorem ok_root_9_10_3_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.l suffix17092 = some suffix17093 := by decide +kernel

private theorem ok_root_9_10_3_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.r suffix17093 = some suffix17094 := by decide +kernel

private theorem ok_root_9_10_3_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.l suffix17094 = some suffix17124 := by decide +kernel

private theorem ok_root_9_10_3_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.r suffix17124 = some suffix17157 := by decide +kernel

private theorem ok_root_9_10_3_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.l suffix17157 = some suffix17158 := by decide +kernel

private theorem ok_root_9_10_3_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.r suffix17158 = some suffix17159 := by decide +kernel

private theorem ok_root_9_10_3_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.l suffix17159 = some suffix17175 := by decide +kernel

private theorem ok_root_9_10_3_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.r suffix17175 = some suffix17206 := by decide +kernel

private theorem ok_root_9_10_3_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.l suffix17206 = some suffix17207 := by decide +kernel

private theorem ok_root_9_10_3_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.r suffix17207 = some suffix17208 := by decide +kernel

private theorem ok_root_9_10_3_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.l suffix17208 = some suffix17241 := by decide +kernel

private theorem ok_root_9_10_3_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.r suffix17241 = some suffix17274 := by decide +kernel

private theorem ok_root_9_10_3_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.l suffix17274 = some suffix17275 := by decide +kernel

private theorem ok_root_9_10_3_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.r suffix17275 = some suffix17276 := by decide +kernel

private theorem ok_root_9_10_3_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.l suffix17276 = some suffix17307 := by decide +kernel

private theorem ok_root_9_10_3_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.r suffix17307 = some suffix17340 := by decide +kernel

private theorem ok_root_9_10_3_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.l suffix17340 = some suffix17341 := by decide +kernel

private theorem ok_root_9_10_3_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.r suffix17341 = some suffix17365 := by decide +kernel

private theorem ok_root_9_10_3_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.l suffix17365 = some suffix17398 := by decide +kernel

private theorem ok_root_9_10_3_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.r suffix17398 = some suffix17431 := by decide +kernel

private theorem ok_root_9_10_3_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.l suffix17431 = some suffix17432 := by decide +kernel

private theorem ok_root_9_10_3_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.r suffix17432 = some suffix17462 := by decide +kernel

private theorem ok_root_9_10_3_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.l suffix17462 = some suffix17494 := by decide +kernel

private theorem ok_root_9_10_3_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.r suffix17494 = some suffix17527 := by decide +kernel

private theorem ok_root_9_10_3_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.l suffix17527 = some suffix17528 := by decide +kernel

private theorem ok_root_9_10_3_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.r suffix17528 = some suffix17556 := by decide +kernel

private theorem ok_root_9_10_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.l T4_10.r T5_3.l suffix16984 = some suffix17556 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_9.l T4_10.r T5_3.l suffix16985 = some suffix17556
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17208)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17052)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17017)
            · exact ok_root_9_10_3_b26_b0
            · exact ok_root_9_10_3_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17051)
            · exact ok_root_9_10_3_b26_b2
            · exact ok_root_9_10_3_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17063)
            · exact ok_root_9_10_3_b26_b4
            · exact ok_root_9_10_3_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17093)
            · exact ok_root_9_10_3_b26_b6
            · exact ok_root_9_10_3_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17159)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17124)
            · exact ok_root_9_10_3_b26_b8
            · exact ok_root_9_10_3_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17158)
            · exact ok_root_9_10_3_b26_b10
            · exact ok_root_9_10_3_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17175)
            · exact ok_root_9_10_3_b26_b12
            · exact ok_root_9_10_3_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17207)
            · exact ok_root_9_10_3_b26_b14
            · exact ok_root_9_10_3_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17365)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17241)
            · exact ok_root_9_10_3_b26_b16
            · exact ok_root_9_10_3_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17275)
            · exact ok_root_9_10_3_b26_b18
            · exact ok_root_9_10_3_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17307)
            · exact ok_root_9_10_3_b26_b20
            · exact ok_root_9_10_3_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17341)
            · exact ok_root_9_10_3_b26_b22
            · exact ok_root_9_10_3_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17398)
            · exact ok_root_9_10_3_b26_b24
            · exact ok_root_9_10_3_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17432)
            · exact ok_root_9_10_3_b26_b26
            · exact ok_root_9_10_3_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17494)
            · exact ok_root_9_10_3_b26_b28
            · exact ok_root_9_10_3_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17528)
            · exact ok_root_9_10_3_b26_b30
            · exact ok_root_9_10_3_b26_b31

private theorem ok_root_9_10_3_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.l suffix17557 = some suffix17558 := by decide +kernel

private theorem ok_root_9_10_3_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.r suffix17558 = some suffix17559 := by decide +kernel

private theorem ok_root_9_10_3_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.l suffix17559 = some suffix17560 := by decide +kernel

private theorem ok_root_9_10_3_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.r suffix17560 = some suffix17560 := by decide +kernel

private theorem ok_root_9_10_3_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.l suffix17560 = some suffix17561 := by decide +kernel

private theorem ok_root_9_10_3_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.r suffix17561 = some suffix17562 := by decide +kernel

private theorem ok_root_9_10_3_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.l suffix17562 = some suffix17563 := by decide +kernel

private theorem ok_root_9_10_3_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.r suffix17563 = some suffix17563 := by decide +kernel

private theorem ok_root_9_10_3_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.l suffix17563 = some suffix17596 := by decide +kernel

private theorem ok_root_9_10_3_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.r suffix17596 = some suffix17597 := by decide +kernel

private theorem ok_root_9_10_3_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.l suffix17597 = some suffix17598 := by decide +kernel

private theorem ok_root_9_10_3_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.r suffix17598 = some suffix17599 := by decide +kernel

private theorem ok_root_9_10_3_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.l suffix17599 = some suffix17630 := by decide +kernel

private theorem ok_root_9_10_3_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.r suffix17630 = some suffix17631 := by decide +kernel

private theorem ok_root_9_10_3_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.l suffix17631 = some suffix17632 := by decide +kernel

private theorem ok_root_9_10_3_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.r suffix17632 = some suffix17633 := by decide +kernel

private theorem ok_root_9_10_3_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.l suffix17633 = some suffix17666 := by decide +kernel

private theorem ok_root_9_10_3_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.r suffix17666 = some suffix17667 := by decide +kernel

private theorem ok_root_9_10_3_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.l suffix17667 = some suffix17668 := by decide +kernel

private theorem ok_root_9_10_3_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.r suffix17668 = some suffix17669 := by decide +kernel

private theorem ok_root_9_10_3_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.l suffix17669 = some suffix17701 := by decide +kernel

private theorem ok_root_9_10_3_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.r suffix17701 = some suffix17702 := by decide +kernel

private theorem ok_root_9_10_3_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.l suffix17702 = some suffix17703 := by decide +kernel

private theorem ok_root_9_10_3_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.r suffix17703 = some suffix17704 := by decide +kernel

private theorem ok_root_9_10_3_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.l suffix17704 = some suffix17737 := by decide +kernel

private theorem ok_root_9_10_3_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.r suffix17737 = some suffix17763 := by decide +kernel

private theorem ok_root_9_10_3_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.l suffix17763 = some suffix17788 := by decide +kernel

private theorem ok_root_9_10_3_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.r suffix17788 = some suffix17789 := by decide +kernel

private theorem ok_root_9_10_3_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.l suffix17789 = some suffix17822 := by decide +kernel

private theorem ok_root_9_10_3_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.r suffix17822 = some suffix17854 := by decide +kernel

private theorem ok_root_9_10_3_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.l suffix17854 = some suffix17881 := by decide +kernel

private theorem ok_root_9_10_3_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.r suffix17881 = some suffix17882 := by decide +kernel

private theorem ok_root_9_10_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.l T4_10.r T5_3.r suffix17556 = some suffix17882 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_9.l T4_10.r T5_3.r suffix17557 = some suffix17882
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17633)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17558)
            · exact ok_root_9_10_3_b27_b0
            · exact ok_root_9_10_3_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17560)
            · exact ok_root_9_10_3_b27_b2
            · exact ok_root_9_10_3_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17561)
            · exact ok_root_9_10_3_b27_b4
            · exact ok_root_9_10_3_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17563)
            · exact ok_root_9_10_3_b27_b6
            · exact ok_root_9_10_3_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17599)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17596)
            · exact ok_root_9_10_3_b27_b8
            · exact ok_root_9_10_3_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17598)
            · exact ok_root_9_10_3_b27_b10
            · exact ok_root_9_10_3_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17630)
            · exact ok_root_9_10_3_b27_b12
            · exact ok_root_9_10_3_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17632)
            · exact ok_root_9_10_3_b27_b14
            · exact ok_root_9_10_3_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17704)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17669)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17666)
            · exact ok_root_9_10_3_b27_b16
            · exact ok_root_9_10_3_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17668)
            · exact ok_root_9_10_3_b27_b18
            · exact ok_root_9_10_3_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17701)
            · exact ok_root_9_10_3_b27_b20
            · exact ok_root_9_10_3_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17703)
            · exact ok_root_9_10_3_b27_b22
            · exact ok_root_9_10_3_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17737)
            · exact ok_root_9_10_3_b27_b24
            · exact ok_root_9_10_3_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17788)
            · exact ok_root_9_10_3_b27_b26
            · exact ok_root_9_10_3_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17822)
            · exact ok_root_9_10_3_b27_b28
            · exact ok_root_9_10_3_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17881)
            · exact ok_root_9_10_3_b27_b30
            · exact ok_root_9_10_3_b27_b31

private theorem ok_root_9_10_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.r T4_10.l T5_3.l suffix17882 = some suffix18057 := by decide +kernel

private theorem ok_root_9_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.r T4_10.l T5_3.r suffix18057 = some suffix18209 := by decide +kernel

private theorem ok_root_9_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.r T4_10.r T5_3.l suffix18209 = some suffix18317 := by decide +kernel

private theorem ok_root_9_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.r T4_10.r T5_3.r suffix18317 = some suffix18414 := by decide +kernel

private theorem ok_root_9_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_9.v).add T4_10.v).add T5_3.v) T1_2 T2_1 T3_9 T4_10 T5_3 suffix13999 = some suffix18414 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_9 T4_10 T5_3 suffix14000 = some suffix18414
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14653)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14095)
            · exact ok_root_9_10_3_b0
            · exact ok_root_9_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14102)
            · exact ok_root_9_10_3_b2
            · exact ok_root_9_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14104)
            · exact ok_root_9_10_3_b4
            · exact ok_root_9_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14104)
            · exact ok_root_9_10_3_b6
            · exact ok_root_9_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14640)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14483)
            · exact ok_root_9_10_3_b8
            · exact ok_root_9_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14633)
            · exact ok_root_9_10_3_b10
            · exact ok_root_9_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14645)
            · exact ok_root_9_10_3_b12
            · exact ok_root_9_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14652)
            · exact ok_root_9_10_3_b14
            · exact ok_root_9_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15291)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15107)
            · exact ok_root_9_10_3_b16
            · exact ok_root_9_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15270)
            · exact ok_root_9_10_3_b18
            · exact ok_root_9_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15285)
            · exact ok_root_9_10_3_b20
            · exact ok_root_9_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15290)
            · exact ok_root_9_10_3_b22
            · exact ok_root_9_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17882)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16331)
            · exact ok_root_9_10_3_b24
            · exact ok_root_9_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17556)
            · exact ok_root_9_10_3_b26
            · exact ok_root_9_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18057)
            · exact ok_root_9_10_3_b28
            · exact ok_root_9_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18317)
            · exact ok_root_9_10_3_b30
            · exact ok_root_9_10_3_b31

private theorem ok_root_9_10_4 : run_root_9_10 T5_4 suffix18414 = some suffix18427 := by decide +kernel

private theorem ok_root_9_10_5 : run_root_9_10 T5_5 suffix18427 = some suffix18428 := by decide +kernel

private theorem ok_root_9_10_6 : run_root_9_10 T5_6 suffix18428 = some suffix18428 := by decide +kernel

private theorem ok_root_9_10_7 : run_root_9_10 T5_7 suffix18428 = some suffix18428 := by decide +kernel

private theorem ok_root_9_10_8 : run_root_9_10 T5_8 suffix18428 = some suffix18428 := by decide +kernel

private theorem ok_root_9_10_9 : run_root_9_10 T5_9 suffix18428 = some suffix18428 := by decide +kernel

private theorem ok_root_9_10_10 : run_root_9_10 T5_10 suffix18428 = some suffix18428 := by decide +kernel

private theorem ok_root_9_10_11 : run_root_9_10 T5_11 suffix18428 = some suffix18428 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix13602 = some suffix18428 := by
  have h12 : allH [] run_root_9_10 suffix18428 = some suffix18428 := rfl
  have h11 := prepend (f := run_root_9_10) ok_root_9_10_11 h12
  have h10 := prepend (f := run_root_9_10) ok_root_9_10_10 h11
  have h9 := prepend (f := run_root_9_10) ok_root_9_10_9 h10
  have h8 := prepend (f := run_root_9_10) ok_root_9_10_8 h9
  have h7 := prepend (f := run_root_9_10) ok_root_9_10_7 h8
  have h6 := prepend (f := run_root_9_10) ok_root_9_10_6 h7
  have h5 := prepend (f := run_root_9_10) ok_root_9_10_5 h6
  have h4 := prepend (f := run_root_9_10) ok_root_9_10_4 h5
  have h3 := prepend (f := run_root_9_10) ok_root_9_10_3 h4
  have h2 := prepend (f := run_root_9_10) ok_root_9_10_2 h3
  have h1 := prepend (f := run_root_9_10) ok_root_9_10_1 h2
  have h0 := prepend (f := run_root_9_10) ok_root_9_10_0 h1
  exact h0

private theorem ok_root_9_11 : run_root_9 T4_11 suffix18428 = some suffix18439 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix13093 = some suffix18439 := by
  have h12 : allH [] run_root_9 suffix18439 = some suffix18439 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix18439 = some suffix18490 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix18490 = some suffix18506 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_1.v) T1_2 T2_1 L3 L4 L5 suffix0 = some suffix18506 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_1 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_01

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_2_1 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_1 L3 L4 L5 hs_2_1 = true := by
  rw [Replay02_01.original]
  exact Replay02_01.checked
#print axioms sub2_2_1
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_2_1 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
