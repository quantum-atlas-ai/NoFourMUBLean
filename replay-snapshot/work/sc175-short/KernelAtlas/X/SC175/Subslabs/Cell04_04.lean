import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell04_04
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_4.v).add v.v) T1_4 T2_4 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix15 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix15 = some suffix55 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix55 = some suffix196 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix196 = some suffix258 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix258 = some suffix277 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix277 = some suffix284 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix284 = some suffix333 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_4.v).add T3_7.v).add v.v) T1_4 T2_4 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix333 = some suffix334 := by decide +kernel

private noncomputable def run_root_7_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_4.v).add T3_7.v).add T4_1.v).add v.v) T1_4 T2_4 T3_7 T4_1 v

private theorem ok_root_7_1_0 : run_root_7_1 T5_0 suffix334 = some suffix334 := by decide +kernel

private theorem ok_root_7_1_1 : run_root_7_1 T5_1 suffix334 = some suffix338 := by decide +kernel

private theorem ok_root_7_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.l T4_1.l T5_2.l suffix339 = some suffix340 := by decide +kernel

private theorem ok_root_7_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.l T4_1.l T5_2.r suffix340 = some suffix340 := by decide +kernel

private theorem ok_root_7_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.l T4_1.r T5_2.l suffix340 = some suffix348 := by decide +kernel

private theorem ok_root_7_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.l T4_1.r T5_2.r suffix348 = some suffix356 := by decide +kernel

private theorem ok_root_7_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.r T4_1.l T5_2.l suffix356 = some suffix356 := by decide +kernel

private theorem ok_root_7_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.r T4_1.l T5_2.r suffix356 = some suffix356 := by decide +kernel

private theorem ok_root_7_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.r T4_1.r T5_2.l suffix356 = some suffix357 := by decide +kernel

private theorem ok_root_7_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.r T4_1.r T5_2.r suffix357 = some suffix358 := by decide +kernel

private theorem ok_root_7_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.l T4_1.l T5_2.l suffix358 = some suffix358 := by decide +kernel

private theorem ok_root_7_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.l T4_1.l T5_2.r suffix358 = some suffix358 := by decide +kernel

private theorem ok_root_7_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.l T4_1.r T5_2.l suffix358 = some suffix358 := by decide +kernel

private theorem ok_root_7_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.l T4_1.r T5_2.r suffix358 = some suffix359 := by decide +kernel

private theorem ok_root_7_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.r T4_1.l T5_2.l suffix359 = some suffix359 := by decide +kernel

private theorem ok_root_7_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.r T4_1.l T5_2.r suffix359 = some suffix359 := by decide +kernel

private theorem ok_root_7_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.r T4_1.r T5_2.l suffix359 = some suffix359 := by decide +kernel

private theorem ok_root_7_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.r T4_1.r T5_2.r suffix359 = some suffix359 := by decide +kernel

private theorem ok_root_7_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.l T4_1.l T5_2.l suffix359 = some suffix362 := by decide +kernel

private theorem ok_root_7_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.l T4_1.l T5_2.r suffix362 = some suffix366 := by decide +kernel

private theorem ok_root_7_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.l T4_1.r T5_2.l suffix366 = some suffix491 := by decide +kernel

private theorem ok_root_7_1_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.l suffix492 = some suffix493 := by decide +kernel

private theorem ok_root_7_1_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.r suffix493 = some suffix494 := by decide +kernel

private theorem ok_root_7_1_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.l suffix494 = some suffix495 := by decide +kernel

private theorem ok_root_7_1_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.r suffix495 = some suffix496 := by decide +kernel

private theorem ok_root_7_1_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.l suffix496 = some suffix497 := by decide +kernel

private theorem ok_root_7_1_2_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.r suffix497 = some suffix498 := by decide +kernel

private theorem ok_root_7_1_2_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.l suffix498 = some suffix529 := by decide +kernel

private theorem ok_root_7_1_2_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.r suffix529 = some suffix543 := by decide +kernel

private theorem ok_root_7_1_2_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.l suffix543 = some suffix544 := by decide +kernel

private theorem ok_root_7_1_2_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.r suffix544 = some suffix545 := by decide +kernel

private theorem ok_root_7_1_2_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.l suffix545 = some suffix546 := by decide +kernel

private theorem ok_root_7_1_2_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.r suffix546 = some suffix547 := by decide +kernel

private theorem ok_root_7_1_2_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.l suffix547 = some suffix548 := by decide +kernel

private theorem ok_root_7_1_2_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.r suffix548 = some suffix549 := by decide +kernel

private theorem ok_root_7_1_2_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.l suffix549 = some suffix571 := by decide +kernel

private theorem ok_root_7_1_2_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.r suffix571 = some suffix586 := by decide +kernel

private theorem ok_root_7_1_2_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.l suffix586 = some suffix587 := by decide +kernel

private theorem ok_root_7_1_2_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.r suffix587 = some suffix588 := by decide +kernel

private theorem ok_root_7_1_2_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.l suffix588 = some suffix589 := by decide +kernel

private theorem ok_root_7_1_2_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.r suffix589 = some suffix590 := by decide +kernel

private theorem ok_root_7_1_2_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.l suffix590 = some suffix619 := by decide +kernel

private theorem ok_root_7_1_2_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.r suffix619 = some suffix620 := by decide +kernel

private theorem ok_root_7_1_2_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.l suffix620 = some suffix653 := by decide +kernel

private theorem ok_root_7_1_2_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.r suffix653 = some suffix685 := by decide +kernel

private theorem ok_root_7_1_2_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.l suffix685 = some suffix686 := by decide +kernel

private theorem ok_root_7_1_2_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.r suffix686 = some suffix687 := by decide +kernel

private theorem ok_root_7_1_2_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.l suffix687 = some suffix688 := by decide +kernel

private theorem ok_root_7_1_2_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.r suffix688 = some suffix689 := by decide +kernel

private theorem ok_root_7_1_2_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.l suffix689 = some suffix706 := by decide +kernel

private theorem ok_root_7_1_2_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.r suffix706 = some suffix719 := by decide +kernel

private theorem ok_root_7_1_2_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.l suffix719 = some suffix752 := by decide +kernel

private theorem ok_root_7_1_2_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.r suffix752 = some suffix785 := by decide +kernel

private theorem ok_root_7_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.l T4_1.r T5_2.r suffix491 = some suffix785 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_4.l T3_7.l T4_1.r T5_2.r suffix492 = some suffix785
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
            · exact ok_root_7_1_2_b19_b0
            · exact ok_root_7_1_2_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix495)
            · exact ok_root_7_1_2_b19_b2
            · exact ok_root_7_1_2_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix497)
            · exact ok_root_7_1_2_b19_b4
            · exact ok_root_7_1_2_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix529)
            · exact ok_root_7_1_2_b19_b6
            · exact ok_root_7_1_2_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix547)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
            · exact ok_root_7_1_2_b19_b8
            · exact ok_root_7_1_2_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix546)
            · exact ok_root_7_1_2_b19_b10
            · exact ok_root_7_1_2_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix548)
            · exact ok_root_7_1_2_b19_b12
            · exact ok_root_7_1_2_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
            · exact ok_root_7_1_2_b19_b14
            · exact ok_root_7_1_2_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix685)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
            · exact ok_root_7_1_2_b19_b16
            · exact ok_root_7_1_2_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
            · exact ok_root_7_1_2_b19_b18
            · exact ok_root_7_1_2_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_7_1_2_b19_b20
            · exact ok_root_7_1_2_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
            · exact ok_root_7_1_2_b19_b22
            · exact ok_root_7_1_2_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix686)
            · exact ok_root_7_1_2_b19_b24
            · exact ok_root_7_1_2_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix688)
            · exact ok_root_7_1_2_b19_b26
            · exact ok_root_7_1_2_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix706)
            · exact ok_root_7_1_2_b19_b28
            · exact ok_root_7_1_2_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
            · exact ok_root_7_1_2_b19_b30
            · exact ok_root_7_1_2_b19_b31

private theorem ok_root_7_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.r T4_1.l T5_2.l suffix785 = some suffix786 := by decide +kernel

private theorem ok_root_7_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.r T4_1.l T5_2.r suffix786 = some suffix787 := by decide +kernel

private theorem ok_root_7_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.r T4_1.r T5_2.l suffix787 = some suffix840 := by decide +kernel

private theorem ok_root_7_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.r T4_1.r T5_2.r suffix840 = some suffix1007 := by decide +kernel

private theorem ok_root_7_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.l T4_1.l T5_2.l suffix1007 = some suffix1007 := by decide +kernel

private theorem ok_root_7_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.l T4_1.l T5_2.r suffix1007 = some suffix1008 := by decide +kernel

private theorem ok_root_7_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.l T4_1.r T5_2.l suffix1008 = some suffix1011 := by decide +kernel

private theorem ok_root_7_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.l T4_1.r T5_2.r suffix1011 = some suffix1071 := by decide +kernel

private theorem ok_root_7_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.r T4_1.l T5_2.l suffix1071 = some suffix1071 := by decide +kernel

private theorem ok_root_7_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.r T4_1.l T5_2.r suffix1071 = some suffix1071 := by decide +kernel

private theorem ok_root_7_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.r T4_1.r T5_2.l suffix1071 = some suffix1073 := by decide +kernel

private theorem ok_root_7_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.r T4_1.r T5_2.r suffix1073 = some suffix1110 := by decide +kernel

private theorem ok_root_7_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_4.v).add T3_7.v).add T4_1.v).add T5_2.v) T1_4 T2_4 T3_7 T4_1 T5_2 suffix338 = some suffix1110 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_4 T3_7 T4_1 T5_2 suffix339 = some suffix1110
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix356)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix340)
            · exact ok_root_7_1_2_b0
            · exact ok_root_7_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_7_1_2_b2
            · exact ok_root_7_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix356)
            · exact ok_root_7_1_2_b4
            · exact ok_root_7_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix357)
            · exact ok_root_7_1_2_b6
            · exact ok_root_7_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
            · exact ok_root_7_1_2_b8
            · exact ok_root_7_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
            · exact ok_root_7_1_2_b10
            · exact ok_root_7_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
            · exact ok_root_7_1_2_b12
            · exact ok_root_7_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
            · exact ok_root_7_1_2_b14
            · exact ok_root_7_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1007)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix785)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
            · exact ok_root_7_1_2_b16
            · exact ok_root_7_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix491)
            · exact ok_root_7_1_2_b18
            · exact ok_root_7_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix786)
            · exact ok_root_7_1_2_b20
            · exact ok_root_7_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_7_1_2_b22
            · exact ok_root_7_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1007)
            · exact ok_root_7_1_2_b24
            · exact ok_root_7_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1011)
            · exact ok_root_7_1_2_b26
            · exact ok_root_7_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_7_1_2_b28
            · exact ok_root_7_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1073)
            · exact ok_root_7_1_2_b30
            · exact ok_root_7_1_2_b31

private theorem ok_root_7_1_3 : run_root_7_1 T5_3 suffix1110 = some suffix1184 := by decide +kernel

private theorem ok_root_7_1_4 : run_root_7_1 T5_4 suffix1184 = some suffix1184 := by decide +kernel

private theorem ok_root_7_1_5 : run_root_7_1 T5_5 suffix1184 = some suffix1184 := by decide +kernel

private theorem ok_root_7_1_6 : run_root_7_1 T5_6 suffix1184 = some suffix1184 := by decide +kernel

private theorem ok_root_7_1_7 : run_root_7_1 T5_7 suffix1184 = some suffix1184 := by decide +kernel

private theorem ok_root_7_1_8 : run_root_7_1 T5_8 suffix1184 = some suffix1184 := by decide +kernel

private theorem ok_root_7_1_9 : run_root_7_1 T5_9 suffix1184 = some suffix1184 := by decide +kernel

private theorem ok_root_7_1_10 : run_root_7_1 T5_10 suffix1184 = some suffix1184 := by decide +kernel

private theorem ok_root_7_1_11 : run_root_7_1 T5_11 suffix1184 = some suffix1184 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix334 = some suffix1184 := by
  have h12 : allH [] run_root_7_1 suffix1184 = some suffix1184 := rfl
  have h11 := prepend (f := run_root_7_1) ok_root_7_1_11 h12
  have h10 := prepend (f := run_root_7_1) ok_root_7_1_10 h11
  have h9 := prepend (f := run_root_7_1) ok_root_7_1_9 h10
  have h8 := prepend (f := run_root_7_1) ok_root_7_1_8 h9
  have h7 := prepend (f := run_root_7_1) ok_root_7_1_7 h8
  have h6 := prepend (f := run_root_7_1) ok_root_7_1_6 h7
  have h5 := prepend (f := run_root_7_1) ok_root_7_1_5 h6
  have h4 := prepend (f := run_root_7_1) ok_root_7_1_4 h5
  have h3 := prepend (f := run_root_7_1) ok_root_7_1_3 h4
  have h2 := prepend (f := run_root_7_1) ok_root_7_1_2 h3
  have h1 := prepend (f := run_root_7_1) ok_root_7_1_1 h2
  have h0 := prepend (f := run_root_7_1) ok_root_7_1_0 h1
  exact h0

private noncomputable def run_root_7_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_4.v).add T3_7.v).add T4_2.v).add v.v) T1_4 T2_4 T3_7 T4_2 v

private theorem ok_root_7_2_0 : run_root_7_2 T5_0 suffix1184 = some suffix1185 := by decide +kernel

private theorem ok_root_7_2_1 : run_root_7_2 T5_1 suffix1185 = some suffix1191 := by decide +kernel

private theorem ok_root_7_2_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.l T4_2.l T5_2.l suffix1192 = some suffix1193 := by decide +kernel

private theorem ok_root_7_2_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.l T4_2.l T5_2.r suffix1193 = some suffix1210 := by decide +kernel

private theorem ok_root_7_2_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.l T4_2.r T5_2.l suffix1210 = some suffix1211 := by decide +kernel

private theorem ok_root_7_2_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.l T4_2.r T5_2.r suffix1211 = some suffix1212 := by decide +kernel

private theorem ok_root_7_2_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.r T4_2.l T5_2.l suffix1212 = some suffix1213 := by decide +kernel

private theorem ok_root_7_2_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.r T4_2.l T5_2.r suffix1213 = some suffix1214 := by decide +kernel

private theorem ok_root_7_2_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.r T4_2.r T5_2.l suffix1214 = some suffix1215 := by decide +kernel

private theorem ok_root_7_2_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.r T4_2.r T5_2.r suffix1215 = some suffix1216 := by decide +kernel

private theorem ok_root_7_2_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.l T4_2.l T5_2.l suffix1216 = some suffix1217 := by decide +kernel

private theorem ok_root_7_2_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.l T4_2.l T5_2.r suffix1217 = some suffix1218 := by decide +kernel

private theorem ok_root_7_2_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.l T4_2.r T5_2.l suffix1218 = some suffix1218 := by decide +kernel

private theorem ok_root_7_2_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.l T4_2.r T5_2.r suffix1218 = some suffix1219 := by decide +kernel

private theorem ok_root_7_2_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.r T4_2.l T5_2.l suffix1219 = some suffix1219 := by decide +kernel

private theorem ok_root_7_2_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.r T4_2.l T5_2.r suffix1219 = some suffix1220 := by decide +kernel

private theorem ok_root_7_2_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.r T4_2.r T5_2.l suffix1220 = some suffix1220 := by decide +kernel

private theorem ok_root_7_2_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.r T4_2.r T5_2.r suffix1220 = some suffix1221 := by decide +kernel

private theorem ok_root_7_2_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.l T4_2.l T5_2.l suffix1221 = some suffix1342 := by decide +kernel

private theorem ok_root_7_2_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.l suffix1343 = some suffix1344 := by decide +kernel

private theorem ok_root_7_2_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.r suffix1344 = some suffix1345 := by decide +kernel

private theorem ok_root_7_2_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.l suffix1345 = some suffix1346 := by decide +kernel

private theorem ok_root_7_2_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.r suffix1346 = some suffix1347 := by decide +kernel

private theorem ok_root_7_2_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.l suffix1347 = some suffix1348 := by decide +kernel

private theorem ok_root_7_2_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.r suffix1348 = some suffix1349 := by decide +kernel

private theorem ok_root_7_2_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.l suffix1349 = some suffix1382 := by decide +kernel

private theorem ok_root_7_2_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.r suffix1382 = some suffix1383 := by decide +kernel

private theorem ok_root_7_2_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.l suffix1383 = some suffix1384 := by decide +kernel

private theorem ok_root_7_2_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.r suffix1384 = some suffix1385 := by decide +kernel

private theorem ok_root_7_2_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.l suffix1385 = some suffix1386 := by decide +kernel

private theorem ok_root_7_2_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.r suffix1386 = some suffix1387 := by decide +kernel

private theorem ok_root_7_2_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.l suffix1387 = some suffix1420 := by decide +kernel

private theorem ok_root_7_2_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.r suffix1420 = some suffix1452 := by decide +kernel

private theorem ok_root_7_2_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.l suffix1452 = some suffix1453 := by decide +kernel

private theorem ok_root_7_2_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.r suffix1453 = some suffix1486 := by decide +kernel

private theorem ok_root_7_2_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.l suffix1486 = some suffix1487 := by decide +kernel

private theorem ok_root_7_2_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_2.l.l T5_2.r.r suffix1487 = some suffix1488 := by decide +kernel

private theorem ok_root_7_2_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.l suffix1488 = some suffix1489 := by decide +kernel

private theorem ok_root_7_2_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_2.l.r T5_2.r.r suffix1489 = some suffix1490 := by decide +kernel

private theorem ok_root_7_2_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.l suffix1490 = some suffix1523 := by decide +kernel

private theorem ok_root_7_2_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_2.l.l T5_2.r.r suffix1523 = some suffix1556 := by decide +kernel

private theorem ok_root_7_2_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.l suffix1556 = some suffix1589 := by decide +kernel

private theorem ok_root_7_2_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_2.l.r T5_2.r.r suffix1589 = some suffix1622 := by decide +kernel

private theorem ok_root_7_2_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.l suffix1622 = some suffix1623 := by decide +kernel

private theorem ok_root_7_2_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_2.l.l T5_2.r.r suffix1623 = some suffix1624 := by decide +kernel

private theorem ok_root_7_2_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.l suffix1624 = some suffix1625 := by decide +kernel

private theorem ok_root_7_2_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_2.l.r T5_2.r.r suffix1625 = some suffix1626 := by decide +kernel

private theorem ok_root_7_2_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.l suffix1626 = some suffix1659 := by decide +kernel

private theorem ok_root_7_2_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_2.l.l T5_2.r.r suffix1659 = some suffix1692 := by decide +kernel

private theorem ok_root_7_2_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.l suffix1692 = some suffix1725 := by decide +kernel

private theorem ok_root_7_2_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_2.l.r T5_2.r.r suffix1725 = some suffix1758 := by decide +kernel

private theorem ok_root_7_2_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.l T4_2.l T5_2.r suffix1342 = some suffix1758 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_4.l T3_7.l T4_2.l T5_2.r suffix1343 = some suffix1758
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1383)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1344)
            · exact ok_root_7_2_2_b17_b0
            · exact ok_root_7_2_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1346)
            · exact ok_root_7_2_2_b17_b2
            · exact ok_root_7_2_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1348)
            · exact ok_root_7_2_2_b17_b4
            · exact ok_root_7_2_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1382)
            · exact ok_root_7_2_2_b17_b6
            · exact ok_root_7_2_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1384)
            · exact ok_root_7_2_2_b17_b8
            · exact ok_root_7_2_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1386)
            · exact ok_root_7_2_2_b17_b10
            · exact ok_root_7_2_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1420)
            · exact ok_root_7_2_2_b17_b12
            · exact ok_root_7_2_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
            · exact ok_root_7_2_2_b17_b14
            · exact ok_root_7_2_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1490)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
            · exact ok_root_7_2_2_b17_b16
            · exact ok_root_7_2_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
            · exact ok_root_7_2_2_b17_b18
            · exact ok_root_7_2_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1523)
            · exact ok_root_7_2_2_b17_b20
            · exact ok_root_7_2_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1589)
            · exact ok_root_7_2_2_b17_b22
            · exact ok_root_7_2_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
            · exact ok_root_7_2_2_b17_b24
            · exact ok_root_7_2_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
            · exact ok_root_7_2_2_b17_b26
            · exact ok_root_7_2_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
            · exact ok_root_7_2_2_b17_b28
            · exact ok_root_7_2_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1725)
            · exact ok_root_7_2_2_b17_b30
            · exact ok_root_7_2_2_b17_b31

private theorem ok_root_7_2_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.l T4_2.r T5_2.l suffix1758 = some suffix1767 := by decide +kernel

private theorem ok_root_7_2_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.l T4_2.r T5_2.r suffix1767 = some suffix1848 := by decide +kernel

private theorem ok_root_7_2_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.r T4_2.l T5_2.l suffix1848 = some suffix1983 := by decide +kernel

private theorem ok_root_7_2_2_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.l suffix1984 = some suffix1985 := by decide +kernel

private theorem ok_root_7_2_2_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.r suffix1985 = some suffix1986 := by decide +kernel

private theorem ok_root_7_2_2_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.l suffix1986 = some suffix1987 := by decide +kernel

private theorem ok_root_7_2_2_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.r suffix1987 = some suffix1988 := by decide +kernel

private theorem ok_root_7_2_2_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.l suffix1988 = some suffix1989 := by decide +kernel

private theorem ok_root_7_2_2_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.r suffix1989 = some suffix1989 := by decide +kernel

private theorem ok_root_7_2_2_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.l suffix1989 = some suffix1990 := by decide +kernel

private theorem ok_root_7_2_2_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.r suffix1990 = some suffix1991 := by decide +kernel

private theorem ok_root_7_2_2_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.l suffix1991 = some suffix2014 := by decide +kernel

private theorem ok_root_7_2_2_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.r suffix2014 = some suffix2032 := by decide +kernel

private theorem ok_root_7_2_2_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.l suffix2032 = some suffix2033 := by decide +kernel

private theorem ok_root_7_2_2_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.r suffix2033 = some suffix2034 := by decide +kernel

private theorem ok_root_7_2_2_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.l suffix2034 = some suffix2035 := by decide +kernel

private theorem ok_root_7_2_2_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.r suffix2035 = some suffix2036 := by decide +kernel

private theorem ok_root_7_2_2_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.l suffix2036 = some suffix2037 := by decide +kernel

private theorem ok_root_7_2_2_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.r suffix2037 = some suffix2038 := by decide +kernel

private theorem ok_root_7_2_2_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.l suffix2038 = some suffix2071 := by decide +kernel

private theorem ok_root_7_2_2_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.r.l T4_2.l.l T5_2.r.r suffix2071 = some suffix2096 := by decide +kernel

private theorem ok_root_7_2_2_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.l suffix2096 = some suffix2129 := by decide +kernel

private theorem ok_root_7_2_2_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.r.l T4_2.l.r T5_2.r.r suffix2129 = some suffix2160 := by decide +kernel

private theorem ok_root_7_2_2_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.l suffix2160 = some suffix2179 := by decide +kernel

private theorem ok_root_7_2_2_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.r.r T4_2.l.l T5_2.r.r suffix2179 = some suffix2180 := by decide +kernel

private theorem ok_root_7_2_2_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.l suffix2180 = some suffix2191 := by decide +kernel

private theorem ok_root_7_2_2_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.r.r T4_2.l.r T5_2.r.r suffix2191 = some suffix2192 := by decide +kernel

private theorem ok_root_7_2_2_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.l suffix2192 = some suffix2225 := by decide +kernel

private theorem ok_root_7_2_2_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.r.l T4_2.l.l T5_2.r.r suffix2225 = some suffix2258 := by decide +kernel

private theorem ok_root_7_2_2_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.l suffix2258 = some suffix2291 := by decide +kernel

private theorem ok_root_7_2_2_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.r.l T4_2.l.r T5_2.r.r suffix2291 = some suffix2324 := by decide +kernel

private theorem ok_root_7_2_2_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.l suffix2324 = some suffix2348 := by decide +kernel

private theorem ok_root_7_2_2_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.r.r T4_2.l.l T5_2.r.r suffix2348 = some suffix2370 := by decide +kernel

private theorem ok_root_7_2_2_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.l suffix2370 = some suffix2393 := by decide +kernel

private theorem ok_root_7_2_2_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.r.r T4_2.l.r T5_2.r.r suffix2393 = some suffix2418 := by decide +kernel

private theorem ok_root_7_2_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.r T4_2.l T5_2.r suffix1983 = some suffix2418 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_4.l T3_7.r T4_2.l T5_2.r suffix1984 = some suffix2418
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2038)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1991)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1988)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1985)
            · exact ok_root_7_2_2_b21_b0
            · exact ok_root_7_2_2_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1987)
            · exact ok_root_7_2_2_b21_b2
            · exact ok_root_7_2_2_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
            · exact ok_root_7_2_2_b21_b4
            · exact ok_root_7_2_2_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1990)
            · exact ok_root_7_2_2_b21_b6
            · exact ok_root_7_2_2_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2034)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2014)
            · exact ok_root_7_2_2_b21_b8
            · exact ok_root_7_2_2_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2033)
            · exact ok_root_7_2_2_b21_b10
            · exact ok_root_7_2_2_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2035)
            · exact ok_root_7_2_2_b21_b12
            · exact ok_root_7_2_2_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2037)
            · exact ok_root_7_2_2_b21_b14
            · exact ok_root_7_2_2_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2160)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2071)
            · exact ok_root_7_2_2_b21_b16
            · exact ok_root_7_2_2_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2129)
            · exact ok_root_7_2_2_b21_b18
            · exact ok_root_7_2_2_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
            · exact ok_root_7_2_2_b21_b20
            · exact ok_root_7_2_2_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
            · exact ok_root_7_2_2_b21_b22
            · exact ok_root_7_2_2_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_7_2_2_b21_b24
            · exact ok_root_7_2_2_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
            · exact ok_root_7_2_2_b21_b26
            · exact ok_root_7_2_2_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
            · exact ok_root_7_2_2_b21_b28
            · exact ok_root_7_2_2_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
            · exact ok_root_7_2_2_b21_b30
            · exact ok_root_7_2_2_b21_b31

private theorem ok_root_7_2_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.r T4_2.r T5_2.l suffix2418 = some suffix2424 := by decide +kernel

private theorem ok_root_7_2_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.r T4_2.r T5_2.r suffix2424 = some suffix2510 := by decide +kernel

private theorem ok_root_7_2_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.l T4_2.l T5_2.l suffix2510 = some suffix2511 := by decide +kernel

private theorem ok_root_7_2_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.l T4_2.l T5_2.r suffix2511 = some suffix2686 := by decide +kernel

private theorem ok_root_7_2_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.l T4_2.r T5_2.l suffix2686 = some suffix2687 := by decide +kernel

private theorem ok_root_7_2_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.l T4_2.r T5_2.r suffix2687 = some suffix2736 := by decide +kernel

private theorem ok_root_7_2_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.r T4_2.l T5_2.l suffix2736 = some suffix2743 := by decide +kernel

private theorem ok_root_7_2_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.r T4_2.l T5_2.r suffix2743 = some suffix2983 := by decide +kernel

private theorem ok_root_7_2_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.r T4_2.r T5_2.l suffix2983 = some suffix2984 := by decide +kernel

private theorem ok_root_7_2_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.r T4_2.r T5_2.r suffix2984 = some suffix3030 := by decide +kernel

private theorem ok_root_7_2_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_4.v).add T3_7.v).add T4_2.v).add T5_2.v) T1_4 T2_4 T3_7 T4_2 T5_2 suffix1191 = some suffix3030 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_4 T3_7 T4_2 T5_2 suffix1192 = some suffix3030
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1216)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
            · exact ok_root_7_2_2_b0
            · exact ok_root_7_2_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_7_2_2_b2
            · exact ok_root_7_2_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
            · exact ok_root_7_2_2_b4
            · exact ok_root_7_2_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1215)
            · exact ok_root_7_2_2_b6
            · exact ok_root_7_2_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1217)
            · exact ok_root_7_2_2_b8
            · exact ok_root_7_2_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1218)
            · exact ok_root_7_2_2_b10
            · exact ok_root_7_2_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
            · exact ok_root_7_2_2_b12
            · exact ok_root_7_2_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
            · exact ok_root_7_2_2_b14
            · exact ok_root_7_2_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1848)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_7_2_2_b16
            · exact ok_root_7_2_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1767)
            · exact ok_root_7_2_2_b18
            · exact ok_root_7_2_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
            · exact ok_root_7_2_2_b20
            · exact ok_root_7_2_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2424)
            · exact ok_root_7_2_2_b22
            · exact ok_root_7_2_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
            · exact ok_root_7_2_2_b24
            · exact ok_root_7_2_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2687)
            · exact ok_root_7_2_2_b26
            · exact ok_root_7_2_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
            · exact ok_root_7_2_2_b28
            · exact ok_root_7_2_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2984)
            · exact ok_root_7_2_2_b30
            · exact ok_root_7_2_2_b31

private theorem ok_root_7_2_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_4.l T2_4.l T3_7.l T4_2.l T5_3.l suffix3031 = some suffix3032 := by decide +kernel

private theorem ok_root_7_2_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_4.l T2_4.l T3_7.l T4_2.l T5_3.r suffix3032 = some suffix3032 := by decide +kernel

private theorem ok_root_7_2_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_4.l T2_4.l T3_7.l T4_2.r T5_3.l suffix3032 = some suffix3033 := by decide +kernel

private theorem ok_root_7_2_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_4.l T2_4.l T3_7.l T4_2.r T5_3.r suffix3033 = some suffix3033 := by decide +kernel

private theorem ok_root_7_2_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_4.l T2_4.l T3_7.r T4_2.l T5_3.l suffix3033 = some suffix3034 := by decide +kernel

private theorem ok_root_7_2_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_4.l T2_4.l T3_7.r T4_2.l T5_3.r suffix3034 = some suffix3034 := by decide +kernel

private theorem ok_root_7_2_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_4.l T2_4.l T3_7.r T4_2.r T5_3.l suffix3034 = some suffix3035 := by decide +kernel

private theorem ok_root_7_2_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_4.l T2_4.l T3_7.r T4_2.r T5_3.r suffix3035 = some suffix3035 := by decide +kernel

private theorem ok_root_7_2_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_4.l T2_4.r T3_7.l T4_2.l T5_3.l suffix3035 = some suffix3036 := by decide +kernel

private theorem ok_root_7_2_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_4.l T2_4.r T3_7.l T4_2.l T5_3.r suffix3036 = some suffix3036 := by decide +kernel

private theorem ok_root_7_2_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_4.l T2_4.r T3_7.l T4_2.r T5_3.l suffix3036 = some suffix3037 := by decide +kernel

private theorem ok_root_7_2_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_4.l T2_4.r T3_7.l T4_2.r T5_3.r suffix3037 = some suffix3037 := by decide +kernel

private theorem ok_root_7_2_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_4.l T2_4.r T3_7.r T4_2.l T5_3.l suffix3037 = some suffix3038 := by decide +kernel

private theorem ok_root_7_2_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_4.l T2_4.r T3_7.r T4_2.l T5_3.r suffix3038 = some suffix3038 := by decide +kernel

private theorem ok_root_7_2_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_4.l T2_4.r T3_7.r T4_2.r T5_3.l suffix3038 = some suffix3039 := by decide +kernel

private theorem ok_root_7_2_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_4.l T2_4.r T3_7.r T4_2.r T5_3.r suffix3039 = some suffix3039 := by decide +kernel

private theorem ok_root_7_2_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_4.r T2_4.l T3_7.l T4_2.l T5_3.l suffix3039 = some suffix3124 := by decide +kernel

private theorem ok_root_7_2_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_4.r T2_4.l T3_7.l T4_2.l T5_3.r suffix3124 = some suffix3124 := by decide +kernel

private theorem ok_root_7_2_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_4.r T2_4.l T3_7.l T4_2.r T5_3.l suffix3124 = some suffix3167 := by decide +kernel

private theorem ok_root_7_2_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_4.r T2_4.l T3_7.l T4_2.r T5_3.r suffix3167 = some suffix3168 := by decide +kernel

private theorem ok_root_7_2_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_4.r T2_4.l T3_7.r T4_2.l T5_3.l suffix3168 = some suffix3239 := by decide +kernel

private theorem ok_root_7_2_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_4.r T2_4.l T3_7.r T4_2.l T5_3.r suffix3239 = some suffix3239 := by decide +kernel

private theorem ok_root_7_2_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_4.r T2_4.l T3_7.r T4_2.r T5_3.l suffix3239 = some suffix3276 := by decide +kernel

private theorem ok_root_7_2_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_4.r T2_4.l T3_7.r T4_2.r T5_3.r suffix3276 = some suffix3277 := by decide +kernel

private theorem ok_root_7_2_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_4.r T2_4.r T3_7.l T4_2.l T5_3.l suffix3277 = some suffix3437 := by decide +kernel

private theorem ok_root_7_2_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_4.r T2_4.r T3_7.l T4_2.l T5_3.r suffix3437 = some suffix3438 := by decide +kernel

private theorem ok_root_7_2_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_4.r T2_4.r T3_7.l T4_2.r T5_3.l suffix3438 = some suffix3517 := by decide +kernel

private theorem ok_root_7_2_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_4.r T2_4.r T3_7.l T4_2.r T5_3.r suffix3517 = some suffix3518 := by decide +kernel

private theorem ok_root_7_2_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_4.r T2_4.r T3_7.r T4_2.l T5_3.l suffix3518 = some suffix3692 := by decide +kernel

private theorem ok_root_7_2_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_4.r T2_4.r T3_7.r T4_2.l T5_3.r suffix3692 = some suffix3693 := by decide +kernel

private theorem ok_root_7_2_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_4.r T2_4.r T3_7.r T4_2.r T5_3.l suffix3693 = some suffix3785 := by decide +kernel

private theorem ok_root_7_2_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_4.r T2_4.r T3_7.r T4_2.r T5_3.r suffix3785 = some suffix3787 := by decide +kernel

private theorem ok_root_7_2_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_4.v).add T3_7.v).add T4_2.v).add T5_3.v) T1_4 T2_4 T3_7 T4_2 T5_3 suffix3030 = some suffix3787 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_4 T3_7 T4_2 T5_3 suffix3031 = some suffix3787
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3039)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3033)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
            · exact ok_root_7_2_3_b0
            · exact ok_root_7_2_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3033)
            · exact ok_root_7_2_3_b2
            · exact ok_root_7_2_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
            · exact ok_root_7_2_3_b4
            · exact ok_root_7_2_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
            · exact ok_root_7_2_3_b6
            · exact ok_root_7_2_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3037)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3036)
            · exact ok_root_7_2_3_b8
            · exact ok_root_7_2_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3037)
            · exact ok_root_7_2_3_b10
            · exact ok_root_7_2_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3038)
            · exact ok_root_7_2_3_b12
            · exact ok_root_7_2_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3039)
            · exact ok_root_7_2_3_b14
            · exact ok_root_7_2_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
            · exact ok_root_7_2_3_b16
            · exact ok_root_7_2_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3167)
            · exact ok_root_7_2_3_b18
            · exact ok_root_7_2_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
            · exact ok_root_7_2_3_b20
            · exact ok_root_7_2_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3276)
            · exact ok_root_7_2_3_b22
            · exact ok_root_7_2_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3437)
            · exact ok_root_7_2_3_b24
            · exact ok_root_7_2_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3517)
            · exact ok_root_7_2_3_b26
            · exact ok_root_7_2_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3692)
            · exact ok_root_7_2_3_b28
            · exact ok_root_7_2_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3785)
            · exact ok_root_7_2_3_b30
            · exact ok_root_7_2_3_b31

private theorem ok_root_7_2_4 : run_root_7_2 T5_4 suffix3787 = some suffix3788 := by decide +kernel

private theorem ok_root_7_2_5 : run_root_7_2 T5_5 suffix3788 = some suffix3788 := by decide +kernel

private theorem ok_root_7_2_6 : run_root_7_2 T5_6 suffix3788 = some suffix3788 := by decide +kernel

private theorem ok_root_7_2_7 : run_root_7_2 T5_7 suffix3788 = some suffix3788 := by decide +kernel

private theorem ok_root_7_2_8 : run_root_7_2 T5_8 suffix3788 = some suffix3788 := by decide +kernel

private theorem ok_root_7_2_9 : run_root_7_2 T5_9 suffix3788 = some suffix3788 := by decide +kernel

private theorem ok_root_7_2_10 : run_root_7_2 T5_10 suffix3788 = some suffix3788 := by decide +kernel

private theorem ok_root_7_2_11 : run_root_7_2 T5_11 suffix3788 = some suffix3789 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix1184 = some suffix3789 := by
  have h12 : allH [] run_root_7_2 suffix3789 = some suffix3789 := rfl
  have h11 := prepend (f := run_root_7_2) ok_root_7_2_11 h12
  have h10 := prepend (f := run_root_7_2) ok_root_7_2_10 h11
  have h9 := prepend (f := run_root_7_2) ok_root_7_2_9 h10
  have h8 := prepend (f := run_root_7_2) ok_root_7_2_8 h9
  have h7 := prepend (f := run_root_7_2) ok_root_7_2_7 h8
  have h6 := prepend (f := run_root_7_2) ok_root_7_2_6 h7
  have h5 := prepend (f := run_root_7_2) ok_root_7_2_5 h6
  have h4 := prepend (f := run_root_7_2) ok_root_7_2_4 h5
  have h3 := prepend (f := run_root_7_2) ok_root_7_2_3 h4
  have h2 := prepend (f := run_root_7_2) ok_root_7_2_2 h3
  have h1 := prepend (f := run_root_7_2) ok_root_7_2_1 h2
  have h0 := prepend (f := run_root_7_2) ok_root_7_2_0 h1
  exact h0

private theorem ok_root_7_3 : run_root_7 T4_3 suffix3789 = some suffix3810 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix3810 = some suffix3813 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix3813 = some suffix3816 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix3816 = some suffix3819 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix3819 = some suffix3820 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix3820 = some suffix3821 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix3821 = some suffix3821 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix3821 = some suffix3821 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix3821 = some suffix3821 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix333 = some suffix3821 := by
  have h12 : allH [] run_root_7 suffix3821 = some suffix3821 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix3821 = some suffix3860 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3860 = some suffix3886 := by decide +kernel

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_4.v).add T3_10.v).add v.v) T1_4 T2_4 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix3886 = some suffix3887 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix3887 = some suffix3995 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix3995 = some suffix4201 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix4201 = some suffix4204 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix4204 = some suffix4204 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix4204 = some suffix4204 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix4204 = some suffix4204 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix4204 = some suffix4204 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix4204 = some suffix4204 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix4204 = some suffix4204 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix4204 = some suffix4204 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix4204 = some suffix4204 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix3886 = some suffix4204 := by
  have h12 : allH [] run_root_10 suffix4204 = some suffix4204 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix4204 = some suffix4230 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_4.v) T1_4 T2_4 L3 L4 L5 suffix0 = some suffix4230 := by
  have h12 : allH [] run_root suffix4230 = some suffix4230 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_04

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_4_4 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_4 L3 L4 L5 hs_4_4 = true := by
  rw [Replay04_04.original]
  exact Replay04_04.checked
#print axioms sub2_4_4
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_4_4 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
