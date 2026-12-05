import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell08_03
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_3.v).add v.v) T1_8 T2_3 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix13 = some suffix50 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix50 = some suffix65 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix65 = some suffix72 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix72 = some suffix83 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix83 = some suffix96 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix96 = some suffix120 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix120 = some suffix336 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_3.v).add T3_8.v).add v.v) T1_8 T2_3 T3_8 v L5

private noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_8.v).add T4_0.v).add v.v) T1_8 T2_3 T3_8 T4_0 v

private theorem ok_root_8_0_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.l T4_0.l T5_0.l suffix337 = some suffix338 := by decide +kernel

private theorem ok_root_8_0_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.l T4_0.l T5_0.r suffix338 = some suffix346 := by decide +kernel

private theorem ok_root_8_0_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.l T4_0.r T5_0.l suffix346 = some suffix346 := by decide +kernel

private theorem ok_root_8_0_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.l T4_0.r T5_0.r suffix346 = some suffix346 := by decide +kernel

private theorem ok_root_8_0_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.r T4_0.l T5_0.l suffix346 = some suffix347 := by decide +kernel

private theorem ok_root_8_0_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.r T4_0.l T5_0.r suffix347 = some suffix364 := by decide +kernel

private theorem ok_root_8_0_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.r T4_0.r T5_0.l suffix364 = some suffix364 := by decide +kernel

private theorem ok_root_8_0_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.r T4_0.r T5_0.r suffix364 = some suffix365 := by decide +kernel

private theorem ok_root_8_0_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.l T4_0.l T5_0.l suffix365 = some suffix365 := by decide +kernel

private theorem ok_root_8_0_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.l T4_0.l T5_0.r suffix365 = some suffix368 := by decide +kernel

private theorem ok_root_8_0_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.l T4_0.r T5_0.l suffix368 = some suffix368 := by decide +kernel

private theorem ok_root_8_0_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.l T4_0.r T5_0.r suffix368 = some suffix368 := by decide +kernel

private theorem ok_root_8_0_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.r T4_0.l T5_0.l suffix368 = some suffix369 := by decide +kernel

private theorem ok_root_8_0_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.r T4_0.l T5_0.r suffix369 = some suffix385 := by decide +kernel

private theorem ok_root_8_0_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.r T4_0.r T5_0.l suffix385 = some suffix385 := by decide +kernel

private theorem ok_root_8_0_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.r T4_0.r T5_0.r suffix385 = some suffix386 := by decide +kernel

private theorem ok_root_8_0_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.l T4_0.l T5_0.l suffix386 = some suffix387 := by decide +kernel

private theorem ok_root_8_0_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.l T4_0.l T5_0.r suffix387 = some suffix400 := by decide +kernel

private theorem ok_root_8_0_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.l T4_0.r T5_0.l suffix400 = some suffix400 := by decide +kernel

private theorem ok_root_8_0_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.l T4_0.r T5_0.r suffix400 = some suffix401 := by decide +kernel

private theorem ok_root_8_0_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.r T4_0.l T5_0.l suffix401 = some suffix402 := by decide +kernel

private theorem ok_root_8_0_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.r T4_0.l T5_0.r suffix402 = some suffix517 := by decide +kernel

private theorem ok_root_8_0_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.r T4_0.r T5_0.l suffix517 = some suffix517 := by decide +kernel

private theorem ok_root_8_0_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.r T4_0.r T5_0.r suffix517 = some suffix518 := by decide +kernel

private theorem ok_root_8_0_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.l T4_0.l T5_0.l suffix518 = some suffix519 := by decide +kernel

private theorem ok_root_8_0_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.l T4_0.l T5_0.r suffix519 = some suffix532 := by decide +kernel

private theorem ok_root_8_0_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.l T4_0.r T5_0.l suffix532 = some suffix532 := by decide +kernel

private theorem ok_root_8_0_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.l T4_0.r T5_0.r suffix532 = some suffix532 := by decide +kernel

private theorem ok_root_8_0_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.r T4_0.l T5_0.l suffix532 = some suffix533 := by decide +kernel

private theorem ok_root_8_0_0_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.l T5_0.r.l suffix534 = some suffix535 := by decide +kernel

private theorem ok_root_8_0_0_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.l T5_0.r.r suffix535 = some suffix568 := by decide +kernel

private theorem ok_root_8_0_0_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.r T5_0.r.l suffix568 = some suffix569 := by decide +kernel

private theorem ok_root_8_0_0_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.r T5_0.r.r suffix569 = some suffix570 := by decide +kernel

private theorem ok_root_8_0_0_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.l T5_0.r.l suffix570 = some suffix571 := by decide +kernel

private theorem ok_root_8_0_0_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.l T5_0.r.r suffix571 = some suffix604 := by decide +kernel

private theorem ok_root_8_0_0_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.r T5_0.r.l suffix604 = some suffix605 := by decide +kernel

private theorem ok_root_8_0_0_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.r T5_0.r.r suffix605 = some suffix606 := by decide +kernel

private theorem ok_root_8_0_0_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.l T5_0.r.l suffix606 = some suffix607 := by decide +kernel

private theorem ok_root_8_0_0_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.l T5_0.r.r suffix607 = some suffix638 := by decide +kernel

private theorem ok_root_8_0_0_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.r T5_0.r.l suffix638 = some suffix638 := by decide +kernel

private theorem ok_root_8_0_0_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.r T5_0.r.r suffix638 = some suffix639 := by decide +kernel

private theorem ok_root_8_0_0_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.l T5_0.r.l suffix639 = some suffix640 := by decide +kernel

private theorem ok_root_8_0_0_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.l T5_0.r.r suffix640 = some suffix673 := by decide +kernel

private theorem ok_root_8_0_0_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.r T5_0.r.l suffix673 = some suffix674 := by decide +kernel

private theorem ok_root_8_0_0_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.r T5_0.r.r suffix674 = some suffix675 := by decide +kernel

private theorem ok_root_8_0_0_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.l T5_0.r.l suffix675 = some suffix676 := by decide +kernel

private theorem ok_root_8_0_0_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.l T5_0.r.r suffix676 = some suffix709 := by decide +kernel

private theorem ok_root_8_0_0_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.r T5_0.r.l suffix709 = some suffix710 := by decide +kernel

private theorem ok_root_8_0_0_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.r T5_0.r.r suffix710 = some suffix711 := by decide +kernel

private theorem ok_root_8_0_0_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.l T5_0.r.l suffix711 = some suffix712 := by decide +kernel

private theorem ok_root_8_0_0_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.l T5_0.r.r suffix712 = some suffix745 := by decide +kernel

private theorem ok_root_8_0_0_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.r T5_0.r.l suffix745 = some suffix746 := by decide +kernel

private theorem ok_root_8_0_0_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.r T5_0.r.r suffix746 = some suffix775 := by decide +kernel

private theorem ok_root_8_0_0_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.l T5_0.r.l suffix775 = some suffix776 := by decide +kernel

private theorem ok_root_8_0_0_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.l T5_0.r.r suffix776 = some suffix809 := by decide +kernel

private theorem ok_root_8_0_0_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.r T5_0.r.l suffix809 = some suffix810 := by decide +kernel

private theorem ok_root_8_0_0_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.r T5_0.r.r suffix810 = some suffix811 := by decide +kernel

private theorem ok_root_8_0_0_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.l T5_0.r.l suffix811 = some suffix812 := by decide +kernel

private theorem ok_root_8_0_0_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.l T5_0.r.r suffix812 = some suffix845 := by decide +kernel

private theorem ok_root_8_0_0_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.r T5_0.r.l suffix845 = some suffix846 := by decide +kernel

private theorem ok_root_8_0_0_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.r T5_0.r.r suffix846 = some suffix879 := by decide +kernel

private theorem ok_root_8_0_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.r T4_0.l T5_0.r suffix533 = some suffix879 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_8.r T4_0.l T5_0.r suffix534 = some suffix879
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix675)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix535)
            · exact ok_root_8_0_0_b29_b0
            · exact ok_root_8_0_0_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
            · exact ok_root_8_0_0_b29_b2
            · exact ok_root_8_0_0_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
            · exact ok_root_8_0_0_b29_b4
            · exact ok_root_8_0_0_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_8_0_0_b29_b6
            · exact ok_root_8_0_0_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
            · exact ok_root_8_0_0_b29_b8
            · exact ok_root_8_0_0_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
            · exact ok_root_8_0_0_b29_b10
            · exact ok_root_8_0_0_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_8_0_0_b29_b12
            · exact ok_root_8_0_0_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix674)
            · exact ok_root_8_0_0_b29_b14
            · exact ok_root_8_0_0_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix775)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix711)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
            · exact ok_root_8_0_0_b29_b16
            · exact ok_root_8_0_0_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix710)
            · exact ok_root_8_0_0_b29_b18
            · exact ok_root_8_0_0_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
            · exact ok_root_8_0_0_b29_b20
            · exact ok_root_8_0_0_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
            · exact ok_root_8_0_0_b29_b22
            · exact ok_root_8_0_0_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
            · exact ok_root_8_0_0_b29_b24
            · exact ok_root_8_0_0_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_8_0_0_b29_b26
            · exact ok_root_8_0_0_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_8_0_0_b29_b28
            · exact ok_root_8_0_0_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix846)
            · exact ok_root_8_0_0_b29_b30
            · exact ok_root_8_0_0_b29_b31

private theorem ok_root_8_0_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.r T4_0.r T5_0.l suffix879 = some suffix879 := by decide +kernel

private theorem ok_root_8_0_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.r T4_0.r T5_0.r suffix879 = some suffix884 := by decide +kernel

private theorem ok_root_8_0_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_8.v).add T4_0.v).add T5_0.v) T1_8 T2_3 T3_8 T4_0 T5_0 suffix336 = some suffix884 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_3 T3_8 T4_0 T5_0 suffix337 = some suffix884
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix386)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix338)
            · exact ok_root_8_0_0_b0
            · exact ok_root_8_0_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_8_0_0_b2
            · exact ok_root_8_0_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
            · exact ok_root_8_0_0_b4
            · exact ok_root_8_0_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix364)
            · exact ok_root_8_0_0_b6
            · exact ok_root_8_0_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
            · exact ok_root_8_0_0_b8
            · exact ok_root_8_0_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
            · exact ok_root_8_0_0_b10
            · exact ok_root_8_0_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
            · exact ok_root_8_0_0_b12
            · exact ok_root_8_0_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
            · exact ok_root_8_0_0_b14
            · exact ok_root_8_0_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix518)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix387)
            · exact ok_root_8_0_0_b16
            · exact ok_root_8_0_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix400)
            · exact ok_root_8_0_0_b18
            · exact ok_root_8_0_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
            · exact ok_root_8_0_0_b20
            · exact ok_root_8_0_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_8_0_0_b22
            · exact ok_root_8_0_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix519)
            · exact ok_root_8_0_0_b24
            · exact ok_root_8_0_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix532)
            · exact ok_root_8_0_0_b26
            · exact ok_root_8_0_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix533)
            · exact ok_root_8_0_0_b28
            · exact ok_root_8_0_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix879)
            · exact ok_root_8_0_0_b30
            · exact ok_root_8_0_0_b31

private theorem ok_root_8_0_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.l T4_0.l T5_1.l suffix885 = some suffix896 := by decide +kernel

private theorem ok_root_8_0_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.l T4_0.l T5_1.r suffix896 = some suffix897 := by decide +kernel

private theorem ok_root_8_0_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.l T4_0.r T5_1.l suffix897 = some suffix898 := by decide +kernel

private theorem ok_root_8_0_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.l T4_0.r T5_1.r suffix898 = some suffix898 := by decide +kernel

private theorem ok_root_8_0_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.r T4_0.l T5_1.l suffix898 = some suffix983 := by decide +kernel

private theorem ok_root_8_0_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.r T4_0.l T5_1.r suffix983 = some suffix984 := by decide +kernel

private theorem ok_root_8_0_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.r T4_0.r T5_1.l suffix984 = some suffix987 := by decide +kernel

private theorem ok_root_8_0_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.r T4_0.r T5_1.r suffix987 = some suffix988 := by decide +kernel

private theorem ok_root_8_0_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.l T4_0.l T5_1.l suffix988 = some suffix990 := by decide +kernel

private theorem ok_root_8_0_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.l T4_0.l T5_1.r suffix990 = some suffix990 := by decide +kernel

private theorem ok_root_8_0_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.l T4_0.r T5_1.l suffix990 = some suffix990 := by decide +kernel

private theorem ok_root_8_0_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.l T4_0.r T5_1.r suffix990 = some suffix990 := by decide +kernel

private theorem ok_root_8_0_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.r T4_0.l T5_1.l suffix990 = some suffix1067 := by decide +kernel

private theorem ok_root_8_0_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.r T4_0.l T5_1.r suffix1067 = some suffix1073 := by decide +kernel

private theorem ok_root_8_0_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.r T4_0.r T5_1.l suffix1073 = some suffix1078 := by decide +kernel

private theorem ok_root_8_0_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.r T4_0.r T5_1.r suffix1078 = some suffix1079 := by decide +kernel

private theorem ok_root_8_0_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.l T4_0.l T5_1.l suffix1079 = some suffix1121 := by decide +kernel

private theorem ok_root_8_0_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.l T4_0.l T5_1.r suffix1121 = some suffix1122 := by decide +kernel

private theorem ok_root_8_0_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.l T4_0.r T5_1.l suffix1122 = some suffix1123 := by decide +kernel

private theorem ok_root_8_0_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.l T4_0.r T5_1.r suffix1123 = some suffix1123 := by decide +kernel

private theorem ok_root_8_0_1_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_0.l.l T5_1.l.l suffix1124 = some suffix1125 := by decide +kernel

private theorem ok_root_8_0_1_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_0.l.l T5_1.l.r suffix1125 = some suffix1126 := by decide +kernel

private theorem ok_root_8_0_1_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_0.l.r T5_1.l.l suffix1126 = some suffix1127 := by decide +kernel

private theorem ok_root_8_0_1_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_0.l.r T5_1.l.r suffix1127 = some suffix1128 := by decide +kernel

private theorem ok_root_8_0_1_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_0.l.l T5_1.l.l suffix1128 = some suffix1129 := by decide +kernel

private theorem ok_root_8_0_1_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_0.l.l T5_1.l.r suffix1129 = some suffix1130 := by decide +kernel

private theorem ok_root_8_0_1_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_0.l.r T5_1.l.l suffix1130 = some suffix1131 := by decide +kernel

private theorem ok_root_8_0_1_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_0.l.r T5_1.l.r suffix1131 = some suffix1132 := by decide +kernel

private theorem ok_root_8_0_1_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_0.l.l T5_1.l.l suffix1132 = some suffix1165 := by decide +kernel

private theorem ok_root_8_0_1_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_0.l.l T5_1.l.r suffix1165 = some suffix1194 := by decide +kernel

private theorem ok_root_8_0_1_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_0.l.r T5_1.l.l suffix1194 = some suffix1211 := by decide +kernel

private theorem ok_root_8_0_1_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_0.l.r T5_1.l.r suffix1211 = some suffix1212 := by decide +kernel

private theorem ok_root_8_0_1_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_0.l.l T5_1.l.l suffix1212 = some suffix1245 := by decide +kernel

private theorem ok_root_8_0_1_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_0.l.l T5_1.l.r suffix1245 = some suffix1272 := by decide +kernel

private theorem ok_root_8_0_1_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_0.l.r T5_1.l.l suffix1272 = some suffix1297 := by decide +kernel

private theorem ok_root_8_0_1_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_0.l.r T5_1.l.r suffix1297 = some suffix1316 := by decide +kernel

private theorem ok_root_8_0_1_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_0.l.l T5_1.l.l suffix1316 = some suffix1317 := by decide +kernel

private theorem ok_root_8_0_1_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_0.l.l T5_1.l.r suffix1317 = some suffix1318 := by decide +kernel

private theorem ok_root_8_0_1_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_0.l.r T5_1.l.l suffix1318 = some suffix1319 := by decide +kernel

private theorem ok_root_8_0_1_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_0.l.r T5_1.l.r suffix1319 = some suffix1319 := by decide +kernel

private theorem ok_root_8_0_1_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_0.l.l T5_1.l.l suffix1319 = some suffix1320 := by decide +kernel

private theorem ok_root_8_0_1_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_0.l.l T5_1.l.r suffix1320 = some suffix1321 := by decide +kernel

private theorem ok_root_8_0_1_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_0.l.r T5_1.l.l suffix1321 = some suffix1322 := by decide +kernel

private theorem ok_root_8_0_1_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_0.l.r T5_1.l.r suffix1322 = some suffix1322 := by decide +kernel

private theorem ok_root_8_0_1_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_0.l.l T5_1.l.l suffix1322 = some suffix1355 := by decide +kernel

private theorem ok_root_8_0_1_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_0.l.l T5_1.l.r suffix1355 = some suffix1379 := by decide +kernel

private theorem ok_root_8_0_1_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_0.l.r T5_1.l.l suffix1379 = some suffix1380 := by decide +kernel

private theorem ok_root_8_0_1_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_0.l.r T5_1.l.r suffix1380 = some suffix1381 := by decide +kernel

private theorem ok_root_8_0_1_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_0.l.l T5_1.l.l suffix1381 = some suffix1414 := by decide +kernel

private theorem ok_root_8_0_1_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_0.l.l T5_1.l.r suffix1414 = some suffix1437 := by decide +kernel

private theorem ok_root_8_0_1_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_0.l.r T5_1.l.l suffix1437 = some suffix1438 := by decide +kernel

private theorem ok_root_8_0_1_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_0.l.r T5_1.l.r suffix1438 = some suffix1439 := by decide +kernel

private theorem ok_root_8_0_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.r T4_0.l T5_1.l suffix1123 = some suffix1439 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.l T3_8.r T4_0.l T5_1.l suffix1124 = some suffix1439
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1316)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1125)
            · exact ok_root_8_0_1_b20_b0
            · exact ok_root_8_0_1_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
            · exact ok_root_8_0_1_b20_b2
            · exact ok_root_8_0_1_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
            · exact ok_root_8_0_1_b20_b4
            · exact ok_root_8_0_1_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
            · exact ok_root_8_0_1_b20_b6
            · exact ok_root_8_0_1_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1165)
            · exact ok_root_8_0_1_b20_b8
            · exact ok_root_8_0_1_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_8_0_1_b20_b10
            · exact ok_root_8_0_1_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1245)
            · exact ok_root_8_0_1_b20_b12
            · exact ok_root_8_0_1_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
            · exact ok_root_8_0_1_b20_b14
            · exact ok_root_8_0_1_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1317)
            · exact ok_root_8_0_1_b20_b16
            · exact ok_root_8_0_1_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
            · exact ok_root_8_0_1_b20_b18
            · exact ok_root_8_0_1_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
            · exact ok_root_8_0_1_b20_b20
            · exact ok_root_8_0_1_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
            · exact ok_root_8_0_1_b20_b22
            · exact ok_root_8_0_1_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
            · exact ok_root_8_0_1_b20_b24
            · exact ok_root_8_0_1_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
            · exact ok_root_8_0_1_b20_b26
            · exact ok_root_8_0_1_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1414)
            · exact ok_root_8_0_1_b20_b28
            · exact ok_root_8_0_1_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1438)
            · exact ok_root_8_0_1_b20_b30
            · exact ok_root_8_0_1_b20_b31

private theorem ok_root_8_0_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.r T4_0.l T5_1.r suffix1439 = some suffix1448 := by decide +kernel

private theorem ok_root_8_0_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.r T4_0.r T5_1.l suffix1448 = some suffix1457 := by decide +kernel

private theorem ok_root_8_0_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.r T4_0.r T5_1.r suffix1457 = some suffix1458 := by decide +kernel

private theorem ok_root_8_0_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.l T4_0.l T5_1.l suffix1458 = some suffix1495 := by decide +kernel

private theorem ok_root_8_0_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.l T4_0.l T5_1.r suffix1495 = some suffix1496 := by decide +kernel

private theorem ok_root_8_0_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.l T4_0.r T5_1.l suffix1496 = some suffix1497 := by decide +kernel

private theorem ok_root_8_0_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.l T4_0.r T5_1.r suffix1497 = some suffix1497 := by decide +kernel

private theorem ok_root_8_0_1_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.l suffix1498 = some suffix1531 := by decide +kernel

private theorem ok_root_8_0_1_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.r suffix1531 = some suffix1562 := by decide +kernel

private theorem ok_root_8_0_1_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.l suffix1562 = some suffix1587 := by decide +kernel

private theorem ok_root_8_0_1_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.r suffix1587 = some suffix1604 := by decide +kernel

private theorem ok_root_8_0_1_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.l suffix1604 = some suffix1637 := by decide +kernel

private theorem ok_root_8_0_1_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.r suffix1637 = some suffix1670 := by decide +kernel

private theorem ok_root_8_0_1_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.l suffix1670 = some suffix1703 := by decide +kernel

private theorem ok_root_8_0_1_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.r suffix1703 = some suffix1736 := by decide +kernel

private theorem ok_root_8_0_1_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.l suffix1736 = some suffix1765 := by decide +kernel

private theorem ok_root_8_0_1_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.r suffix1765 = some suffix1776 := by decide +kernel

private theorem ok_root_8_0_1_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.l suffix1776 = some suffix1777 := by decide +kernel

private theorem ok_root_8_0_1_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.r suffix1777 = some suffix1782 := by decide +kernel

private theorem ok_root_8_0_1_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.l suffix1782 = some suffix1815 := by decide +kernel

private theorem ok_root_8_0_1_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.r suffix1815 = some suffix1846 := by decide +kernel

private theorem ok_root_8_0_1_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.l suffix1846 = some suffix1879 := by decide +kernel

private theorem ok_root_8_0_1_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.r suffix1879 = some suffix1908 := by decide +kernel

private theorem ok_root_8_0_1_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.l suffix1908 = some suffix1941 := by decide +kernel

private theorem ok_root_8_0_1_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.r suffix1941 = some suffix1974 := by decide +kernel

private theorem ok_root_8_0_1_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.l suffix1974 = some suffix1999 := by decide +kernel

private theorem ok_root_8_0_1_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.r suffix1999 = some suffix2022 := by decide +kernel

private theorem ok_root_8_0_1_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.l suffix2022 = some suffix2055 := by decide +kernel

private theorem ok_root_8_0_1_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.r suffix2055 = some suffix2088 := by decide +kernel

private theorem ok_root_8_0_1_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.l suffix2088 = some suffix2121 := by decide +kernel

private theorem ok_root_8_0_1_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.r suffix2121 = some suffix2154 := by decide +kernel

private theorem ok_root_8_0_1_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.l suffix2154 = some suffix2187 := by decide +kernel

private theorem ok_root_8_0_1_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.r suffix2187 = some suffix2218 := by decide +kernel

private theorem ok_root_8_0_1_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.l suffix2218 = some suffix2243 := by decide +kernel

private theorem ok_root_8_0_1_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.r suffix2243 = some suffix2264 := by decide +kernel

private theorem ok_root_8_0_1_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.l suffix2264 = some suffix2297 := by decide +kernel

private theorem ok_root_8_0_1_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.r suffix2297 = some suffix2330 := by decide +kernel

private theorem ok_root_8_0_1_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.l suffix2330 = some suffix2363 := by decide +kernel

private theorem ok_root_8_0_1_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.r suffix2363 = some suffix2396 := by decide +kernel

private theorem ok_root_8_0_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.r T4_0.l T5_1.l suffix1497 = some suffix2396 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_8.r T4_0.l T5_1.l suffix1498 = some suffix2396
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1531)
            · exact ok_root_8_0_1_b28_b0
            · exact ok_root_8_0_1_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1587)
            · exact ok_root_8_0_1_b28_b2
            · exact ok_root_8_0_1_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1637)
            · exact ok_root_8_0_1_b28_b4
            · exact ok_root_8_0_1_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1703)
            · exact ok_root_8_0_1_b28_b6
            · exact ok_root_8_0_1_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1782)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
            · exact ok_root_8_0_1_b28_b8
            · exact ok_root_8_0_1_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
            · exact ok_root_8_0_1_b28_b10
            · exact ok_root_8_0_1_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1815)
            · exact ok_root_8_0_1_b28_b12
            · exact ok_root_8_0_1_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
            · exact ok_root_8_0_1_b28_b14
            · exact ok_root_8_0_1_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2154)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
            · exact ok_root_8_0_1_b28_b16
            · exact ok_root_8_0_1_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1999)
            · exact ok_root_8_0_1_b28_b18
            · exact ok_root_8_0_1_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
            · exact ok_root_8_0_1_b28_b20
            · exact ok_root_8_0_1_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2121)
            · exact ok_root_8_0_1_b28_b22
            · exact ok_root_8_0_1_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2187)
            · exact ok_root_8_0_1_b28_b24
            · exact ok_root_8_0_1_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2243)
            · exact ok_root_8_0_1_b28_b26
            · exact ok_root_8_0_1_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
            · exact ok_root_8_0_1_b28_b28
            · exact ok_root_8_0_1_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
            · exact ok_root_8_0_1_b28_b30
            · exact ok_root_8_0_1_b28_b31

private theorem ok_root_8_0_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.r T4_0.l T5_1.r suffix2396 = some suffix2520 := by decide +kernel

private theorem ok_root_8_0_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.r T4_0.r T5_1.l suffix2520 = some suffix2644 := by decide +kernel

private theorem ok_root_8_0_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.r T4_0.r T5_1.r suffix2644 = some suffix2650 := by decide +kernel

private theorem ok_root_8_0_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_8.v).add T4_0.v).add T5_1.v) T1_8 T2_3 T3_8 T4_0 T5_1 suffix884 = some suffix2650 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_3 T3_8 T4_0 T5_1 suffix885 = some suffix2650
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1079)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix988)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix898)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
            · exact ok_root_8_0_1_b0
            · exact ok_root_8_0_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix898)
            · exact ok_root_8_0_1_b2
            · exact ok_root_8_0_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
            · exact ok_root_8_0_1_b4
            · exact ok_root_8_0_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
            · exact ok_root_8_0_1_b6
            · exact ok_root_8_0_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
            · exact ok_root_8_0_1_b8
            · exact ok_root_8_0_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
            · exact ok_root_8_0_1_b10
            · exact ok_root_8_0_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1067)
            · exact ok_root_8_0_1_b12
            · exact ok_root_8_0_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
            · exact ok_root_8_0_1_b14
            · exact ok_root_8_0_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1458)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1121)
            · exact ok_root_8_0_1_b16
            · exact ok_root_8_0_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1123)
            · exact ok_root_8_0_1_b18
            · exact ok_root_8_0_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
            · exact ok_root_8_0_1_b20
            · exact ok_root_8_0_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1457)
            · exact ok_root_8_0_1_b22
            · exact ok_root_8_0_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1497)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1495)
            · exact ok_root_8_0_1_b24
            · exact ok_root_8_0_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1497)
            · exact ok_root_8_0_1_b26
            · exact ok_root_8_0_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2396)
            · exact ok_root_8_0_1_b28
            · exact ok_root_8_0_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2644)
            · exact ok_root_8_0_1_b30
            · exact ok_root_8_0_1_b31

private theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix2650 = some suffix2653 := by decide +kernel

private theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix2653 = some suffix2653 := by decide +kernel

private theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix2653 = some suffix2653 := by decide +kernel

private theorem ok_root_8_0_5 : run_root_8_0 T5_5 suffix2653 = some suffix2653 := by decide +kernel

private theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix2653 = some suffix2653 := by decide +kernel

private theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix2653 = some suffix2653 := by decide +kernel

private theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix2653 = some suffix2653 := by decide +kernel

private theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix2653 = some suffix2653 := by decide +kernel

private theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix2653 = some suffix2653 := by decide +kernel

private theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix2653 = some suffix2654 := by decide +kernel

private theorem ok_root_8_0 : run_root_8 T4_0 suffix336 = some suffix2654 := by
  have h12 : allH [] run_root_8_0 suffix2654 = some suffix2654 := rfl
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

private theorem ok_root_8_1 : run_root_8 T4_1 suffix2654 = some suffix2658 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix2658 = some suffix2660 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix2660 = some suffix2754 := by decide +kernel

private noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_8.v).add T4_11.v).add v.v) T1_8 T2_3 T3_8 T4_11 v

private theorem ok_root_8_11_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.l T4_11.l T5_0.l suffix2755 = some suffix2782 := by decide +kernel

private theorem ok_root_8_11_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.l T4_11.l T5_0.r suffix2782 = some suffix2879 := by decide +kernel

private theorem ok_root_8_11_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.l T4_11.r T5_0.l suffix2879 = some suffix2890 := by decide +kernel

private theorem ok_root_8_11_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.l T4_11.r T5_0.r suffix2890 = some suffix3112 := by decide +kernel

private theorem ok_root_8_11_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.r T4_11.l T5_0.l suffix3112 = some suffix3113 := by decide +kernel

private theorem ok_root_8_11_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.r T4_11.l T5_0.r suffix3113 = some suffix3128 := by decide +kernel

private theorem ok_root_8_11_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.r T4_11.r T5_0.l suffix3128 = some suffix3129 := by decide +kernel

private theorem ok_root_8_11_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.r T4_11.r T5_0.r suffix3129 = some suffix3226 := by decide +kernel

private theorem ok_root_8_11_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.l T4_11.l T5_0.l suffix3226 = some suffix3237 := by decide +kernel

private theorem ok_root_8_11_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.l T4_11.l T5_0.r suffix3237 = some suffix3252 := by decide +kernel

private theorem ok_root_8_11_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.l T4_11.r T5_0.l suffix3252 = some suffix3253 := by decide +kernel

private theorem ok_root_8_11_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.l T4_11.r T5_0.r suffix3253 = some suffix3269 := by decide +kernel

private theorem ok_root_8_11_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.r T4_11.l T5_0.l suffix3269 = some suffix3270 := by decide +kernel

private theorem ok_root_8_11_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.r T4_11.l T5_0.r suffix3270 = some suffix3285 := by decide +kernel

private theorem ok_root_8_11_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.r T4_11.r T5_0.l suffix3285 = some suffix3286 := by decide +kernel

private theorem ok_root_8_11_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.r T4_11.r T5_0.r suffix3286 = some suffix3312 := by decide +kernel

private theorem ok_root_8_11_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.l T4_11.l T5_0.l suffix3312 = some suffix3552 := by decide +kernel

private theorem ok_root_8_11_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.l T3_8.l.l T4_11.l.l T5_0.r.l suffix3553 = some suffix3572 := by decide +kernel

private theorem ok_root_8_11_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.l T3_8.l.l T4_11.l.l T5_0.r.r suffix3572 = some suffix3573 := by decide +kernel

private theorem ok_root_8_11_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.l T3_8.l.l T4_11.l.r T5_0.r.l suffix3573 = some suffix3606 := by decide +kernel

private theorem ok_root_8_11_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.l T3_8.l.l T4_11.l.r T5_0.r.r suffix3606 = some suffix3636 := by decide +kernel

private theorem ok_root_8_11_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.l T3_8.l.r T4_11.l.l T5_0.r.l suffix3636 = some suffix3637 := by decide +kernel

private theorem ok_root_8_11_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.l T3_8.l.r T4_11.l.l T5_0.r.r suffix3637 = some suffix3638 := by decide +kernel

private theorem ok_root_8_11_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.l T3_8.l.r T4_11.l.r T5_0.r.l suffix3638 = some suffix3662 := by decide +kernel

private theorem ok_root_8_11_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.l T3_8.l.r T4_11.l.r T5_0.r.r suffix3662 = some suffix3679 := by decide +kernel

private theorem ok_root_8_11_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.r T3_8.l.l T4_11.l.l T5_0.r.l suffix3679 = some suffix3712 := by decide +kernel

private theorem ok_root_8_11_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.r T3_8.l.l T4_11.l.l T5_0.r.r suffix3712 = some suffix3713 := by decide +kernel

private theorem ok_root_8_11_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.r T3_8.l.l T4_11.l.r T5_0.r.l suffix3713 = some suffix3746 := by decide +kernel

private theorem ok_root_8_11_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.r T3_8.l.l T4_11.l.r T5_0.r.r suffix3746 = some suffix3779 := by decide +kernel

private theorem ok_root_8_11_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.r T3_8.l.r T4_11.l.l T5_0.r.l suffix3779 = some suffix3803 := by decide +kernel

private theorem ok_root_8_11_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.r T3_8.l.r T4_11.l.l T5_0.r.r suffix3803 = some suffix3804 := by decide +kernel

private theorem ok_root_8_11_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.r T3_8.l.r T4_11.l.r T5_0.r.l suffix3804 = some suffix3837 := by decide +kernel

private theorem ok_root_8_11_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.r T3_8.l.r T4_11.l.r T5_0.r.r suffix3837 = some suffix3870 := by decide +kernel

private theorem ok_root_8_11_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.l T3_8.l.l T4_11.l.l T5_0.r.l suffix3870 = some suffix3871 := by decide +kernel

private theorem ok_root_8_11_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.l T3_8.l.l T4_11.l.l T5_0.r.r suffix3871 = some suffix3872 := by decide +kernel

private theorem ok_root_8_11_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.l T3_8.l.l T4_11.l.r T5_0.r.l suffix3872 = some suffix3873 := by decide +kernel

private theorem ok_root_8_11_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.l T3_8.l.l T4_11.l.r T5_0.r.r suffix3873 = some suffix3887 := by decide +kernel

private theorem ok_root_8_11_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.l T3_8.l.r T4_11.l.l T5_0.r.l suffix3887 = some suffix3888 := by decide +kernel

private theorem ok_root_8_11_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.l T3_8.l.r T4_11.l.l T5_0.r.r suffix3888 = some suffix3889 := by decide +kernel

private theorem ok_root_8_11_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.l T3_8.l.r T4_11.l.r T5_0.r.l suffix3889 = some suffix3890 := by decide +kernel

private theorem ok_root_8_11_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.l T3_8.l.r T4_11.l.r T5_0.r.r suffix3890 = some suffix3891 := by decide +kernel

private theorem ok_root_8_11_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.r T3_8.l.l T4_11.l.l T5_0.r.l suffix3891 = some suffix3921 := by decide +kernel

private theorem ok_root_8_11_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.r T3_8.l.l T4_11.l.l T5_0.r.r suffix3921 = some suffix3935 := by decide +kernel

private theorem ok_root_8_11_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.r T3_8.l.l T4_11.l.r T5_0.r.l suffix3935 = some suffix3968 := by decide +kernel

private theorem ok_root_8_11_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.r T3_8.l.l T4_11.l.r T5_0.r.r suffix3968 = some suffix4000 := by decide +kernel

private theorem ok_root_8_11_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.r T3_8.l.r T4_11.l.l T5_0.r.l suffix4000 = some suffix4017 := by decide +kernel

private theorem ok_root_8_11_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.r T3_8.l.r T4_11.l.l T5_0.r.r suffix4017 = some suffix4030 := by decide +kernel

private theorem ok_root_8_11_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.r T3_8.l.r T4_11.l.r T5_0.r.l suffix4030 = some suffix4063 := by decide +kernel

private theorem ok_root_8_11_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.r T3_8.l.r T4_11.l.r T5_0.r.r suffix4063 = some suffix4096 := by decide +kernel

private theorem ok_root_8_11_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.l T4_11.l T5_0.r suffix3552 = some suffix4096 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.l T3_8.l T4_11.l T5_0.r suffix3553 = some suffix4096
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3870)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3679)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3573)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3572)
            · exact ok_root_8_11_0_b17_b0
            · exact ok_root_8_11_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3606)
            · exact ok_root_8_11_0_b17_b2
            · exact ok_root_8_11_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3637)
            · exact ok_root_8_11_0_b17_b4
            · exact ok_root_8_11_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
            · exact ok_root_8_11_0_b17_b6
            · exact ok_root_8_11_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3712)
            · exact ok_root_8_11_0_b17_b8
            · exact ok_root_8_11_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
            · exact ok_root_8_11_0_b17_b10
            · exact ok_root_8_11_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3803)
            · exact ok_root_8_11_0_b17_b12
            · exact ok_root_8_11_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3837)
            · exact ok_root_8_11_0_b17_b14
            · exact ok_root_8_11_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3871)
            · exact ok_root_8_11_0_b17_b16
            · exact ok_root_8_11_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
            · exact ok_root_8_11_0_b17_b18
            · exact ok_root_8_11_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3888)
            · exact ok_root_8_11_0_b17_b20
            · exact ok_root_8_11_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3890)
            · exact ok_root_8_11_0_b17_b22
            · exact ok_root_8_11_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3921)
            · exact ok_root_8_11_0_b17_b24
            · exact ok_root_8_11_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3968)
            · exact ok_root_8_11_0_b17_b26
            · exact ok_root_8_11_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4017)
            · exact ok_root_8_11_0_b17_b28
            · exact ok_root_8_11_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4063)
            · exact ok_root_8_11_0_b17_b30
            · exact ok_root_8_11_0_b17_b31

private theorem ok_root_8_11_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.l T4_11.r T5_0.l suffix4096 = some suffix4111 := by decide +kernel

private theorem ok_root_8_11_0_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.l T3_8.l.l T4_11.r.l T5_0.r.l suffix4112 = some suffix4136 := by decide +kernel

private theorem ok_root_8_11_0_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.l T3_8.l.l T4_11.r.l T5_0.r.r suffix4136 = some suffix4167 := by decide +kernel

private theorem ok_root_8_11_0_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.l T3_8.l.l T4_11.r.r T5_0.r.l suffix4167 = some suffix4168 := by decide +kernel

private theorem ok_root_8_11_0_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.l T3_8.l.l T4_11.r.r T5_0.r.r suffix4168 = some suffix4169 := by decide +kernel

private theorem ok_root_8_11_0_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.l T3_8.l.r T4_11.r.l T5_0.r.l suffix4169 = some suffix4200 := by decide +kernel

private theorem ok_root_8_11_0_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.l T3_8.l.r T4_11.r.l T5_0.r.r suffix4200 = some suffix4233 := by decide +kernel

private theorem ok_root_8_11_0_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.l T3_8.l.r T4_11.r.r T5_0.r.l suffix4233 = some suffix4234 := by decide +kernel

private theorem ok_root_8_11_0_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.l T3_8.l.r T4_11.r.r T5_0.r.r suffix4234 = some suffix4261 := by decide +kernel

private theorem ok_root_8_11_0_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.r T3_8.l.l T4_11.r.l T5_0.r.l suffix4261 = some suffix4293 := by decide +kernel

private theorem ok_root_8_11_0_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.r T3_8.l.l T4_11.r.l T5_0.r.r suffix4293 = some suffix4326 := by decide +kernel

private theorem ok_root_8_11_0_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.r T3_8.l.l T4_11.r.r T5_0.r.l suffix4326 = some suffix4327 := by decide +kernel

private theorem ok_root_8_11_0_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.r T3_8.l.l T4_11.r.r T5_0.r.r suffix4327 = some suffix4328 := by decide +kernel

private theorem ok_root_8_11_0_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.r T3_8.l.r T4_11.r.l T5_0.r.l suffix4328 = some suffix4361 := by decide +kernel

private theorem ok_root_8_11_0_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.r T3_8.l.r T4_11.r.l T5_0.r.r suffix4361 = some suffix4394 := by decide +kernel

private theorem ok_root_8_11_0_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.r T3_8.l.r T4_11.r.r T5_0.r.l suffix4394 = some suffix4422 := by decide +kernel

private theorem ok_root_8_11_0_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.r T3_8.l.r T4_11.r.r T5_0.r.r suffix4422 = some suffix4455 := by decide +kernel

private theorem ok_root_8_11_0_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.l T3_8.l.l T4_11.r.l T5_0.r.l suffix4455 = some suffix4456 := by decide +kernel

private theorem ok_root_8_11_0_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.l T3_8.l.l T4_11.r.l T5_0.r.r suffix4456 = some suffix4457 := by decide +kernel

private theorem ok_root_8_11_0_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.l T3_8.l.l T4_11.r.r T5_0.r.l suffix4457 = some suffix4458 := by decide +kernel

private theorem ok_root_8_11_0_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.l T3_8.l.l T4_11.r.r T5_0.r.r suffix4458 = some suffix4459 := by decide +kernel

private theorem ok_root_8_11_0_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.l T3_8.l.r T4_11.r.l T5_0.r.l suffix4459 = some suffix4460 := by decide +kernel

private theorem ok_root_8_11_0_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.l T3_8.l.r T4_11.r.l T5_0.r.r suffix4460 = some suffix4461 := by decide +kernel

private theorem ok_root_8_11_0_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.l T3_8.l.r T4_11.r.r T5_0.r.l suffix4461 = some suffix4462 := by decide +kernel

private theorem ok_root_8_11_0_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.l T3_8.l.r T4_11.r.r T5_0.r.r suffix4462 = some suffix4463 := by decide +kernel

private theorem ok_root_8_11_0_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.r T3_8.l.l T4_11.r.l T5_0.r.l suffix4463 = some suffix4490 := by decide +kernel

private theorem ok_root_8_11_0_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.r T3_8.l.l T4_11.r.l T5_0.r.r suffix4490 = some suffix4523 := by decide +kernel

private theorem ok_root_8_11_0_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.r T3_8.l.l T4_11.r.r T5_0.r.l suffix4523 = some suffix4524 := by decide +kernel

private theorem ok_root_8_11_0_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.r T3_8.l.l T4_11.r.r T5_0.r.r suffix4524 = some suffix4525 := by decide +kernel

private theorem ok_root_8_11_0_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.r T3_8.l.r T4_11.r.l T5_0.r.l suffix4525 = some suffix4558 := by decide +kernel

private theorem ok_root_8_11_0_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.r T3_8.l.r T4_11.r.l T5_0.r.r suffix4558 = some suffix4591 := by decide +kernel

private theorem ok_root_8_11_0_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.r T3_8.l.r T4_11.r.r T5_0.r.l suffix4591 = some suffix4592 := by decide +kernel

private theorem ok_root_8_11_0_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.r T3_8.l.r T4_11.r.r T5_0.r.r suffix4592 = some suffix4625 := by decide +kernel

private theorem ok_root_8_11_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.l T4_11.r T5_0.r suffix4111 = some suffix4625 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.l T3_8.l T4_11.r T5_0.r suffix4112 = some suffix4625
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4455)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4261)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4169)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4136)
            · exact ok_root_8_11_0_b19_b0
            · exact ok_root_8_11_0_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4168)
            · exact ok_root_8_11_0_b19_b2
            · exact ok_root_8_11_0_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4200)
            · exact ok_root_8_11_0_b19_b4
            · exact ok_root_8_11_0_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4234)
            · exact ok_root_8_11_0_b19_b6
            · exact ok_root_8_11_0_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4328)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4293)
            · exact ok_root_8_11_0_b19_b8
            · exact ok_root_8_11_0_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4327)
            · exact ok_root_8_11_0_b19_b10
            · exact ok_root_8_11_0_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4361)
            · exact ok_root_8_11_0_b19_b12
            · exact ok_root_8_11_0_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4422)
            · exact ok_root_8_11_0_b19_b14
            · exact ok_root_8_11_0_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4463)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4459)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4456)
            · exact ok_root_8_11_0_b19_b16
            · exact ok_root_8_11_0_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4458)
            · exact ok_root_8_11_0_b19_b18
            · exact ok_root_8_11_0_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4460)
            · exact ok_root_8_11_0_b19_b20
            · exact ok_root_8_11_0_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4462)
            · exact ok_root_8_11_0_b19_b22
            · exact ok_root_8_11_0_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4525)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4490)
            · exact ok_root_8_11_0_b19_b24
            · exact ok_root_8_11_0_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4524)
            · exact ok_root_8_11_0_b19_b26
            · exact ok_root_8_11_0_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4558)
            · exact ok_root_8_11_0_b19_b28
            · exact ok_root_8_11_0_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4592)
            · exact ok_root_8_11_0_b19_b30
            · exact ok_root_8_11_0_b19_b31

private theorem ok_root_8_11_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.r T4_11.l T5_0.l suffix4625 = some suffix4640 := by decide +kernel

private theorem ok_root_8_11_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.r T4_11.l T5_0.r suffix4640 = some suffix4749 := by decide +kernel

private theorem ok_root_8_11_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.r T4_11.r T5_0.l suffix4749 = some suffix4764 := by decide +kernel

private theorem ok_root_8_11_0_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_11.r.l T5_0.r.l suffix4765 = some suffix4766 := by decide +kernel

private theorem ok_root_8_11_0_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_11.r.l T5_0.r.r suffix4766 = some suffix4767 := by decide +kernel

private theorem ok_root_8_11_0_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_11.r.r T5_0.r.l suffix4767 = some suffix4768 := by decide +kernel

private theorem ok_root_8_11_0_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_11.r.r T5_0.r.r suffix4768 = some suffix4769 := by decide +kernel

private theorem ok_root_8_11_0_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_11.r.l T5_0.r.l suffix4769 = some suffix4770 := by decide +kernel

private theorem ok_root_8_11_0_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_11.r.l T5_0.r.r suffix4770 = some suffix4771 := by decide +kernel

private theorem ok_root_8_11_0_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_11.r.r T5_0.r.l suffix4771 = some suffix4772 := by decide +kernel

private theorem ok_root_8_11_0_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_11.r.r T5_0.r.r suffix4772 = some suffix4773 := by decide +kernel

private theorem ok_root_8_11_0_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_11.r.l T5_0.r.l suffix4773 = some suffix4806 := by decide +kernel

private theorem ok_root_8_11_0_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_11.r.l T5_0.r.r suffix4806 = some suffix4839 := by decide +kernel

private theorem ok_root_8_11_0_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_11.r.r T5_0.r.l suffix4839 = some suffix4871 := by decide +kernel

private theorem ok_root_8_11_0_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_11.r.r T5_0.r.r suffix4871 = some suffix4904 := by decide +kernel

private theorem ok_root_8_11_0_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_11.r.l T5_0.r.l suffix4904 = some suffix4905 := by decide +kernel

private theorem ok_root_8_11_0_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_11.r.l T5_0.r.r suffix4905 = some suffix4906 := by decide +kernel

private theorem ok_root_8_11_0_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_11.r.r T5_0.r.l suffix4906 = some suffix4907 := by decide +kernel

private theorem ok_root_8_11_0_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_11.r.r T5_0.r.r suffix4907 = some suffix4940 := by decide +kernel

private theorem ok_root_8_11_0_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_11.r.l T5_0.r.l suffix4940 = some suffix4941 := by decide +kernel

private theorem ok_root_8_11_0_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_11.r.l T5_0.r.r suffix4941 = some suffix4942 := by decide +kernel

private theorem ok_root_8_11_0_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_11.r.r T5_0.r.l suffix4942 = some suffix4943 := by decide +kernel

private theorem ok_root_8_11_0_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_11.r.r T5_0.r.r suffix4943 = some suffix4944 := by decide +kernel

private theorem ok_root_8_11_0_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_11.r.l T5_0.r.l suffix4944 = some suffix4945 := by decide +kernel

private theorem ok_root_8_11_0_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_11.r.l T5_0.r.r suffix4945 = some suffix4946 := by decide +kernel

private theorem ok_root_8_11_0_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_11.r.r T5_0.r.l suffix4946 = some suffix4947 := by decide +kernel

private theorem ok_root_8_11_0_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_11.r.r T5_0.r.r suffix4947 = some suffix4948 := by decide +kernel

private theorem ok_root_8_11_0_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_11.r.l T5_0.r.l suffix4948 = some suffix4981 := by decide +kernel

private theorem ok_root_8_11_0_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_11.r.l T5_0.r.r suffix4981 = some suffix5014 := by decide +kernel

private theorem ok_root_8_11_0_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_11.r.r T5_0.r.l suffix5014 = some suffix5045 := by decide +kernel

private theorem ok_root_8_11_0_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_11.r.r T5_0.r.r suffix5045 = some suffix5078 := by decide +kernel

private theorem ok_root_8_11_0_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_11.r.l T5_0.r.l suffix5078 = some suffix5079 := by decide +kernel

private theorem ok_root_8_11_0_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_11.r.l T5_0.r.r suffix5079 = some suffix5080 := by decide +kernel

private theorem ok_root_8_11_0_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_11.r.r T5_0.r.l suffix5080 = some suffix5081 := by decide +kernel

private theorem ok_root_8_11_0_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_11.r.r T5_0.r.r suffix5081 = some suffix5114 := by decide +kernel

private theorem ok_root_8_11_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.r T4_11.r T5_0.r suffix4764 = some suffix5114 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.l T3_8.r T4_11.r T5_0.r suffix4765 = some suffix5114
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4940)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4773)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4769)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4766)
            · exact ok_root_8_11_0_b23_b0
            · exact ok_root_8_11_0_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4768)
            · exact ok_root_8_11_0_b23_b2
            · exact ok_root_8_11_0_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4770)
            · exact ok_root_8_11_0_b23_b4
            · exact ok_root_8_11_0_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4772)
            · exact ok_root_8_11_0_b23_b6
            · exact ok_root_8_11_0_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4806)
            · exact ok_root_8_11_0_b23_b8
            · exact ok_root_8_11_0_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4871)
            · exact ok_root_8_11_0_b23_b10
            · exact ok_root_8_11_0_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4905)
            · exact ok_root_8_11_0_b23_b12
            · exact ok_root_8_11_0_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4907)
            · exact ok_root_8_11_0_b23_b14
            · exact ok_root_8_11_0_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4944)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4941)
            · exact ok_root_8_11_0_b23_b16
            · exact ok_root_8_11_0_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4943)
            · exact ok_root_8_11_0_b23_b18
            · exact ok_root_8_11_0_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4945)
            · exact ok_root_8_11_0_b23_b20
            · exact ok_root_8_11_0_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4947)
            · exact ok_root_8_11_0_b23_b22
            · exact ok_root_8_11_0_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4981)
            · exact ok_root_8_11_0_b23_b24
            · exact ok_root_8_11_0_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
            · exact ok_root_8_11_0_b23_b26
            · exact ok_root_8_11_0_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
            · exact ok_root_8_11_0_b23_b28
            · exact ok_root_8_11_0_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5081)
            · exact ok_root_8_11_0_b23_b30
            · exact ok_root_8_11_0_b23_b31

private theorem ok_root_8_11_0_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.l.l.v) T1_8.r.l T2_3.r.l T3_8.l.l T4_11.l.l T5_0.l.l suffix5115 = some suffix5116 := by decide +kernel

private theorem ok_root_8_11_0_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.l.r.v) T1_8.r.l T2_3.r.l T3_8.l.l T4_11.l.l T5_0.l.r suffix5116 = some suffix5136 := by decide +kernel

private theorem ok_root_8_11_0_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.l.l.v) T1_8.r.l T2_3.r.l T3_8.l.l T4_11.l.r T5_0.l.l suffix5136 = some suffix5137 := by decide +kernel

private theorem ok_root_8_11_0_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.l.r.v) T1_8.r.l T2_3.r.l T3_8.l.l T4_11.l.r T5_0.l.r suffix5137 = some suffix5158 := by decide +kernel

private theorem ok_root_8_11_0_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.l.l.v) T1_8.r.l T2_3.r.l T3_8.l.r T4_11.l.l T5_0.l.l suffix5158 = some suffix5159 := by decide +kernel

private theorem ok_root_8_11_0_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.l.r.v) T1_8.r.l T2_3.r.l T3_8.l.r T4_11.l.l T5_0.l.r suffix5159 = some suffix5188 := by decide +kernel

private theorem ok_root_8_11_0_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.l.l.v) T1_8.r.l T2_3.r.l T3_8.l.r T4_11.l.r T5_0.l.l suffix5188 = some suffix5189 := by decide +kernel

private theorem ok_root_8_11_0_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.l.r.v) T1_8.r.l T2_3.r.l T3_8.l.r T4_11.l.r T5_0.l.r suffix5189 = some suffix5222 := by decide +kernel

private theorem ok_root_8_11_0_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.l.l.v) T1_8.r.l T2_3.r.r T3_8.l.l T4_11.l.l T5_0.l.l suffix5222 = some suffix5223 := by decide +kernel

private theorem ok_root_8_11_0_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.l.r.v) T1_8.r.l T2_3.r.r T3_8.l.l T4_11.l.l T5_0.l.r suffix5223 = some suffix5224 := by decide +kernel

private theorem ok_root_8_11_0_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.l.l.v) T1_8.r.l T2_3.r.r T3_8.l.l T4_11.l.r T5_0.l.l suffix5224 = some suffix5224 := by decide +kernel

private theorem ok_root_8_11_0_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.l.r.v) T1_8.r.l T2_3.r.r T3_8.l.l T4_11.l.r T5_0.l.r suffix5224 = some suffix5225 := by decide +kernel

private theorem ok_root_8_11_0_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.l.l.v) T1_8.r.l T2_3.r.r T3_8.l.r T4_11.l.l T5_0.l.l suffix5225 = some suffix5226 := by decide +kernel

private theorem ok_root_8_11_0_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.l.r.v) T1_8.r.l T2_3.r.r T3_8.l.r T4_11.l.l T5_0.l.r suffix5226 = some suffix5227 := by decide +kernel

private theorem ok_root_8_11_0_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.l.l.v) T1_8.r.l T2_3.r.r T3_8.l.r T4_11.l.r T5_0.l.l suffix5227 = some suffix5228 := by decide +kernel

private theorem ok_root_8_11_0_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.l.r.v) T1_8.r.l T2_3.r.r T3_8.l.r T4_11.l.r T5_0.l.r suffix5228 = some suffix5229 := by decide +kernel

private theorem ok_root_8_11_0_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.l.l.v) T1_8.r.r T2_3.r.l T3_8.l.l T4_11.l.l T5_0.l.l suffix5229 = some suffix5230 := by decide +kernel

private theorem ok_root_8_11_0_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.l.r.v) T1_8.r.r T2_3.r.l T3_8.l.l T4_11.l.l T5_0.l.r suffix5230 = some suffix5256 := by decide +kernel

private theorem ok_root_8_11_0_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.l.l.v) T1_8.r.r T2_3.r.l T3_8.l.l T4_11.l.r T5_0.l.l suffix5256 = some suffix5257 := by decide +kernel

private theorem ok_root_8_11_0_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.l.r.v) T1_8.r.r T2_3.r.l T3_8.l.l T4_11.l.r T5_0.l.r suffix5257 = some suffix5279 := by decide +kernel

private theorem ok_root_8_11_0_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.l.l.v) T1_8.r.r T2_3.r.l T3_8.l.r T4_11.l.l T5_0.l.l suffix5279 = some suffix5280 := by decide +kernel

private theorem ok_root_8_11_0_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.l.r.v) T1_8.r.r T2_3.r.l T3_8.l.r T4_11.l.l T5_0.l.r suffix5280 = some suffix5313 := by decide +kernel

private theorem ok_root_8_11_0_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.l.l.v) T1_8.r.r T2_3.r.l T3_8.l.r T4_11.l.r T5_0.l.l suffix5313 = some suffix5314 := by decide +kernel

private theorem ok_root_8_11_0_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.l.r.v) T1_8.r.r T2_3.r.l T3_8.l.r T4_11.l.r T5_0.l.r suffix5314 = some suffix5347 := by decide +kernel

private theorem ok_root_8_11_0_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.l.l.v) T1_8.r.r T2_3.r.r T3_8.l.l T4_11.l.l T5_0.l.l suffix5347 = some suffix5348 := by decide +kernel

private theorem ok_root_8_11_0_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.l.r.v) T1_8.r.r T2_3.r.r T3_8.l.l T4_11.l.l T5_0.l.r suffix5348 = some suffix5349 := by decide +kernel

private theorem ok_root_8_11_0_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.l.l.v) T1_8.r.r T2_3.r.r T3_8.l.l T4_11.l.r T5_0.l.l suffix5349 = some suffix5350 := by decide +kernel

private theorem ok_root_8_11_0_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.l.r.v) T1_8.r.r T2_3.r.r T3_8.l.l T4_11.l.r T5_0.l.r suffix5350 = some suffix5351 := by decide +kernel

private theorem ok_root_8_11_0_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.l.l.v) T1_8.r.r T2_3.r.r T3_8.l.r T4_11.l.l T5_0.l.l suffix5351 = some suffix5352 := by decide +kernel

private theorem ok_root_8_11_0_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.l.r.v) T1_8.r.r T2_3.r.r T3_8.l.r T4_11.l.l T5_0.l.r suffix5352 = some suffix5369 := by decide +kernel

private theorem ok_root_8_11_0_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.l.l.v) T1_8.r.r T2_3.r.r T3_8.l.r T4_11.l.r T5_0.l.l suffix5369 = some suffix5370 := by decide +kernel

private theorem ok_root_8_11_0_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.l.r.v) T1_8.r.r T2_3.r.r T3_8.l.r T4_11.l.r T5_0.l.r suffix5370 = some suffix5402 := by decide +kernel

private theorem ok_root_8_11_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.l T4_11.l T5_0.l suffix5114 = some suffix5402 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_8.l T4_11.l T5_0.l suffix5115 = some suffix5402
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5229)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5222)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5116)
            · exact ok_root_8_11_0_b24_b0
            · exact ok_root_8_11_0_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5137)
            · exact ok_root_8_11_0_b24_b2
            · exact ok_root_8_11_0_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5159)
            · exact ok_root_8_11_0_b24_b4
            · exact ok_root_8_11_0_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5189)
            · exact ok_root_8_11_0_b24_b6
            · exact ok_root_8_11_0_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5225)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5223)
            · exact ok_root_8_11_0_b24_b8
            · exact ok_root_8_11_0_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5224)
            · exact ok_root_8_11_0_b24_b10
            · exact ok_root_8_11_0_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5226)
            · exact ok_root_8_11_0_b24_b12
            · exact ok_root_8_11_0_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
            · exact ok_root_8_11_0_b24_b14
            · exact ok_root_8_11_0_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5279)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5230)
            · exact ok_root_8_11_0_b24_b16
            · exact ok_root_8_11_0_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5257)
            · exact ok_root_8_11_0_b24_b18
            · exact ok_root_8_11_0_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
            · exact ok_root_8_11_0_b24_b20
            · exact ok_root_8_11_0_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
            · exact ok_root_8_11_0_b24_b22
            · exact ok_root_8_11_0_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
            · exact ok_root_8_11_0_b24_b24
            · exact ok_root_8_11_0_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5350)
            · exact ok_root_8_11_0_b24_b26
            · exact ok_root_8_11_0_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
            · exact ok_root_8_11_0_b24_b28
            · exact ok_root_8_11_0_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5370)
            · exact ok_root_8_11_0_b24_b30
            · exact ok_root_8_11_0_b24_b31

private theorem ok_root_8_11_0_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.l suffix5403 = some suffix5427 := by decide +kernel

private theorem ok_root_8_11_0_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.r suffix5427 = some suffix5428 := by decide +kernel

private theorem ok_root_8_11_0_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.l suffix5428 = some suffix5460 := by decide +kernel

private theorem ok_root_8_11_0_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.r suffix5460 = some suffix5487 := by decide +kernel

private theorem ok_root_8_11_0_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.l suffix5487 = some suffix5518 := by decide +kernel

private theorem ok_root_8_11_0_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.r suffix5518 = some suffix5519 := by decide +kernel

private theorem ok_root_8_11_0_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.l suffix5519 = some suffix5552 := by decide +kernel

private theorem ok_root_8_11_0_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.r suffix5552 = some suffix5585 := by decide +kernel

private theorem ok_root_8_11_0_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.l suffix5585 = some suffix5586 := by decide +kernel

private theorem ok_root_8_11_0_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.r suffix5586 = some suffix5587 := by decide +kernel

private theorem ok_root_8_11_0_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.l suffix5587 = some suffix5588 := by decide +kernel

private theorem ok_root_8_11_0_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.r suffix5588 = some suffix5589 := by decide +kernel

private theorem ok_root_8_11_0_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.l suffix5589 = some suffix5590 := by decide +kernel

private theorem ok_root_8_11_0_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.r suffix5590 = some suffix5591 := by decide +kernel

private theorem ok_root_8_11_0_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.l suffix5591 = some suffix5592 := by decide +kernel

private theorem ok_root_8_11_0_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.r suffix5592 = some suffix5618 := by decide +kernel

private theorem ok_root_8_11_0_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.l suffix5618 = some suffix5649 := by decide +kernel

private theorem ok_root_8_11_0_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.r suffix5649 = some suffix5664 := by decide +kernel

private theorem ok_root_8_11_0_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.l suffix5664 = some suffix5697 := by decide +kernel

private theorem ok_root_8_11_0_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.r suffix5697 = some suffix5730 := by decide +kernel

private theorem ok_root_8_11_0_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.l suffix5730 = some suffix5763 := by decide +kernel

private theorem ok_root_8_11_0_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.r suffix5763 = some suffix5764 := by decide +kernel

private theorem ok_root_8_11_0_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.l suffix5764 = some suffix5797 := by decide +kernel

private theorem ok_root_8_11_0_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.r suffix5797 = some suffix5830 := by decide +kernel

private theorem ok_root_8_11_0_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.l suffix5830 = some suffix5840 := by decide +kernel

private theorem ok_root_8_11_0_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.r suffix5840 = some suffix5841 := by decide +kernel

private theorem ok_root_8_11_0_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.l suffix5841 = some suffix5864 := by decide +kernel

private theorem ok_root_8_11_0_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.r suffix5864 = some suffix5865 := by decide +kernel

private theorem ok_root_8_11_0_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.l suffix5865 = some suffix5892 := by decide +kernel

private theorem ok_root_8_11_0_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.r suffix5892 = some suffix5893 := by decide +kernel

private theorem ok_root_8_11_0_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.l suffix5893 = some suffix5926 := by decide +kernel

private theorem ok_root_8_11_0_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.r suffix5926 = some suffix5959 := by decide +kernel

private theorem ok_root_8_11_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.l T4_11.l T5_0.r suffix5402 = some suffix5959 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_8.l T4_11.l T5_0.r suffix5403 = some suffix5959
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5618)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5585)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5487)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5427)
            · exact ok_root_8_11_0_b25_b0
            · exact ok_root_8_11_0_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5460)
            · exact ok_root_8_11_0_b25_b2
            · exact ok_root_8_11_0_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5518)
            · exact ok_root_8_11_0_b25_b4
            · exact ok_root_8_11_0_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5552)
            · exact ok_root_8_11_0_b25_b6
            · exact ok_root_8_11_0_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5589)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5586)
            · exact ok_root_8_11_0_b25_b8
            · exact ok_root_8_11_0_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5588)
            · exact ok_root_8_11_0_b25_b10
            · exact ok_root_8_11_0_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5590)
            · exact ok_root_8_11_0_b25_b12
            · exact ok_root_8_11_0_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5592)
            · exact ok_root_8_11_0_b25_b14
            · exact ok_root_8_11_0_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5830)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5730)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5649)
            · exact ok_root_8_11_0_b25_b16
            · exact ok_root_8_11_0_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5697)
            · exact ok_root_8_11_0_b25_b18
            · exact ok_root_8_11_0_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5763)
            · exact ok_root_8_11_0_b25_b20
            · exact ok_root_8_11_0_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5797)
            · exact ok_root_8_11_0_b25_b22
            · exact ok_root_8_11_0_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5840)
            · exact ok_root_8_11_0_b25_b24
            · exact ok_root_8_11_0_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5864)
            · exact ok_root_8_11_0_b25_b26
            · exact ok_root_8_11_0_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5892)
            · exact ok_root_8_11_0_b25_b28
            · exact ok_root_8_11_0_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5926)
            · exact ok_root_8_11_0_b25_b30
            · exact ok_root_8_11_0_b25_b31

private theorem ok_root_8_11_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.l T4_11.r T5_0.l suffix5959 = some suffix5975 := by decide +kernel

private theorem ok_root_8_11_0_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.l.l T4_11.r.l T5_0.r.l suffix5976 = some suffix5998 := by decide +kernel

private theorem ok_root_8_11_0_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.l.l T4_11.r.l T5_0.r.r suffix5998 = some suffix6024 := by decide +kernel

private theorem ok_root_8_11_0_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.l.l T4_11.r.r T5_0.r.l suffix6024 = some suffix6025 := by decide +kernel

private theorem ok_root_8_11_0_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.l.l T4_11.r.r T5_0.r.r suffix6025 = some suffix6026 := by decide +kernel

private theorem ok_root_8_11_0_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.l.r T4_11.r.l T5_0.r.l suffix6026 = some suffix6059 := by decide +kernel

private theorem ok_root_8_11_0_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.l.r T4_11.r.l T5_0.r.r suffix6059 = some suffix6092 := by decide +kernel

private theorem ok_root_8_11_0_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.l.r T4_11.r.r T5_0.r.l suffix6092 = some suffix6122 := by decide +kernel

private theorem ok_root_8_11_0_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.l.r T4_11.r.r T5_0.r.r suffix6122 = some suffix6155 := by decide +kernel

private theorem ok_root_8_11_0_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.l.l T4_11.r.l T5_0.r.l suffix6155 = some suffix6156 := by decide +kernel

private theorem ok_root_8_11_0_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.l.l T4_11.r.l T5_0.r.r suffix6156 = some suffix6157 := by decide +kernel

private theorem ok_root_8_11_0_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.l.l T4_11.r.r T5_0.r.l suffix6157 = some suffix6157 := by decide +kernel

private theorem ok_root_8_11_0_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.l.l T4_11.r.r T5_0.r.r suffix6157 = some suffix6158 := by decide +kernel

private theorem ok_root_8_11_0_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.l.r T4_11.r.l T5_0.r.l suffix6158 = some suffix6159 := by decide +kernel

private theorem ok_root_8_11_0_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.l.r T4_11.r.l T5_0.r.r suffix6159 = some suffix6189 := by decide +kernel

private theorem ok_root_8_11_0_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.l.r T4_11.r.r T5_0.r.l suffix6189 = some suffix6190 := by decide +kernel

private theorem ok_root_8_11_0_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.l.r T4_11.r.r T5_0.r.r suffix6190 = some suffix6191 := by decide +kernel

private theorem ok_root_8_11_0_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.l.l T4_11.r.l T5_0.r.l suffix6191 = some suffix6217 := by decide +kernel

private theorem ok_root_8_11_0_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.l.l T4_11.r.l T5_0.r.r suffix6217 = some suffix6247 := by decide +kernel

private theorem ok_root_8_11_0_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.l.l T4_11.r.r T5_0.r.l suffix6247 = some suffix6248 := by decide +kernel

private theorem ok_root_8_11_0_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.l.l T4_11.r.r T5_0.r.r suffix6248 = some suffix6249 := by decide +kernel

private theorem ok_root_8_11_0_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.l.r T4_11.r.l T5_0.r.l suffix6249 = some suffix6282 := by decide +kernel

private theorem ok_root_8_11_0_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.l.r T4_11.r.l T5_0.r.r suffix6282 = some suffix6315 := by decide +kernel

private theorem ok_root_8_11_0_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.l.r T4_11.r.r T5_0.r.l suffix6315 = some suffix6345 := by decide +kernel

private theorem ok_root_8_11_0_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.l.r T4_11.r.r T5_0.r.r suffix6345 = some suffix6378 := by decide +kernel

private theorem ok_root_8_11_0_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.l.l T4_11.r.l T5_0.r.l suffix6378 = some suffix6379 := by decide +kernel

private theorem ok_root_8_11_0_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.l.l T4_11.r.l T5_0.r.r suffix6379 = some suffix6380 := by decide +kernel

private theorem ok_root_8_11_0_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.l.l T4_11.r.r T5_0.r.l suffix6380 = some suffix6381 := by decide +kernel

private theorem ok_root_8_11_0_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.l.l T4_11.r.r T5_0.r.r suffix6381 = some suffix6382 := by decide +kernel

private theorem ok_root_8_11_0_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.l.r T4_11.r.l T5_0.r.l suffix6382 = some suffix6415 := by decide +kernel

private theorem ok_root_8_11_0_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.l.r T4_11.r.l T5_0.r.r suffix6415 = some suffix6448 := by decide +kernel

private theorem ok_root_8_11_0_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.l.r T4_11.r.r T5_0.r.l suffix6448 = some suffix6449 := by decide +kernel

private theorem ok_root_8_11_0_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.l.r T4_11.r.r T5_0.r.r suffix6449 = some suffix6481 := by decide +kernel

private theorem ok_root_8_11_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.l T4_11.r T5_0.r suffix5975 = some suffix6481 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_8.l T4_11.r T5_0.r suffix5976 = some suffix6481
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6191)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6155)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6026)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5998)
            · exact ok_root_8_11_0_b27_b0
            · exact ok_root_8_11_0_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6025)
            · exact ok_root_8_11_0_b27_b2
            · exact ok_root_8_11_0_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6059)
            · exact ok_root_8_11_0_b27_b4
            · exact ok_root_8_11_0_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6122)
            · exact ok_root_8_11_0_b27_b6
            · exact ok_root_8_11_0_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6156)
            · exact ok_root_8_11_0_b27_b8
            · exact ok_root_8_11_0_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6157)
            · exact ok_root_8_11_0_b27_b10
            · exact ok_root_8_11_0_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6159)
            · exact ok_root_8_11_0_b27_b12
            · exact ok_root_8_11_0_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6190)
            · exact ok_root_8_11_0_b27_b14
            · exact ok_root_8_11_0_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6378)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6217)
            · exact ok_root_8_11_0_b27_b16
            · exact ok_root_8_11_0_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6248)
            · exact ok_root_8_11_0_b27_b18
            · exact ok_root_8_11_0_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6282)
            · exact ok_root_8_11_0_b27_b20
            · exact ok_root_8_11_0_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6345)
            · exact ok_root_8_11_0_b27_b22
            · exact ok_root_8_11_0_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6379)
            · exact ok_root_8_11_0_b27_b24
            · exact ok_root_8_11_0_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6381)
            · exact ok_root_8_11_0_b27_b26
            · exact ok_root_8_11_0_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6415)
            · exact ok_root_8_11_0_b27_b28
            · exact ok_root_8_11_0_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6449)
            · exact ok_root_8_11_0_b27_b30
            · exact ok_root_8_11_0_b27_b31

private theorem ok_root_8_11_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.r T4_11.l T5_0.l suffix6481 = some suffix6578 := by decide +kernel

private theorem ok_root_8_11_0_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.l.l T5_0.r.l suffix6579 = some suffix6580 := by decide +kernel

private theorem ok_root_8_11_0_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.l.l T5_0.r.r suffix6580 = some suffix6581 := by decide +kernel

private theorem ok_root_8_11_0_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.l.r T5_0.r.l suffix6581 = some suffix6614 := by decide +kernel

private theorem ok_root_8_11_0_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.l.r T5_0.r.r suffix6614 = some suffix6647 := by decide +kernel

private theorem ok_root_8_11_0_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.l.l T5_0.r.l suffix6647 = some suffix6648 := by decide +kernel

private theorem ok_root_8_11_0_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.l.l T5_0.r.r suffix6648 = some suffix6649 := by decide +kernel

private theorem ok_root_8_11_0_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.l.r T5_0.r.l suffix6649 = some suffix6650 := by decide +kernel

private theorem ok_root_8_11_0_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.l.r T5_0.r.r suffix6650 = some suffix6651 := by decide +kernel

private theorem ok_root_8_11_0_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.l.l T5_0.r.l suffix6651 = some suffix6652 := by decide +kernel

private theorem ok_root_8_11_0_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.l.l T5_0.r.r suffix6652 = some suffix6653 := by decide +kernel

private theorem ok_root_8_11_0_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.l.r T5_0.r.l suffix6653 = some suffix6685 := by decide +kernel

private theorem ok_root_8_11_0_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.l.r T5_0.r.r suffix6685 = some suffix6716 := by decide +kernel

private theorem ok_root_8_11_0_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.l.l T5_0.r.l suffix6716 = some suffix6717 := by decide +kernel

private theorem ok_root_8_11_0_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.l.l T5_0.r.r suffix6717 = some suffix6718 := by decide +kernel

private theorem ok_root_8_11_0_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.l.r T5_0.r.l suffix6718 = some suffix6719 := by decide +kernel

private theorem ok_root_8_11_0_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.l.r T5_0.r.r suffix6719 = some suffix6720 := by decide +kernel

private theorem ok_root_8_11_0_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.l.l T5_0.r.l suffix6720 = some suffix6721 := by decide +kernel

private theorem ok_root_8_11_0_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.l.l T5_0.r.r suffix6721 = some suffix6722 := by decide +kernel

private theorem ok_root_8_11_0_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.l.r T5_0.r.l suffix6722 = some suffix6755 := by decide +kernel

private theorem ok_root_8_11_0_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.l.r T5_0.r.r suffix6755 = some suffix6788 := by decide +kernel

private theorem ok_root_8_11_0_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.l.l T5_0.r.l suffix6788 = some suffix6789 := by decide +kernel

private theorem ok_root_8_11_0_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.l.l T5_0.r.r suffix6789 = some suffix6790 := by decide +kernel

private theorem ok_root_8_11_0_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.l.r T5_0.r.l suffix6790 = some suffix6820 := by decide +kernel

private theorem ok_root_8_11_0_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.l.r T5_0.r.r suffix6820 = some suffix6821 := by decide +kernel

private theorem ok_root_8_11_0_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.l.l T5_0.r.l suffix6821 = some suffix6822 := by decide +kernel

private theorem ok_root_8_11_0_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.l.l T5_0.r.r suffix6822 = some suffix6823 := by decide +kernel

private theorem ok_root_8_11_0_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.l.r T5_0.r.l suffix6823 = some suffix6856 := by decide +kernel

private theorem ok_root_8_11_0_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.l.r T5_0.r.r suffix6856 = some suffix6889 := by decide +kernel

private theorem ok_root_8_11_0_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.l.l T5_0.r.l suffix6889 = some suffix6890 := by decide +kernel

private theorem ok_root_8_11_0_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.l.l T5_0.r.r suffix6890 = some suffix6891 := by decide +kernel

private theorem ok_root_8_11_0_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.l.r T5_0.r.l suffix6891 = some suffix6924 := by decide +kernel

private theorem ok_root_8_11_0_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.l.r T5_0.r.r suffix6924 = some suffix6957 := by decide +kernel

private theorem ok_root_8_11_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.r T4_11.l T5_0.r suffix6578 = some suffix6957 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_8.r T4_11.l T5_0.r suffix6579 = some suffix6957
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6720)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6651)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6580)
            · exact ok_root_8_11_0_b29_b0
            · exact ok_root_8_11_0_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6614)
            · exact ok_root_8_11_0_b29_b2
            · exact ok_root_8_11_0_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6648)
            · exact ok_root_8_11_0_b29_b4
            · exact ok_root_8_11_0_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6650)
            · exact ok_root_8_11_0_b29_b6
            · exact ok_root_8_11_0_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6716)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6652)
            · exact ok_root_8_11_0_b29_b8
            · exact ok_root_8_11_0_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6685)
            · exact ok_root_8_11_0_b29_b10
            · exact ok_root_8_11_0_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6717)
            · exact ok_root_8_11_0_b29_b12
            · exact ok_root_8_11_0_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6719)
            · exact ok_root_8_11_0_b29_b14
            · exact ok_root_8_11_0_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6821)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6788)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6721)
            · exact ok_root_8_11_0_b29_b16
            · exact ok_root_8_11_0_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6755)
            · exact ok_root_8_11_0_b29_b18
            · exact ok_root_8_11_0_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6789)
            · exact ok_root_8_11_0_b29_b20
            · exact ok_root_8_11_0_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6820)
            · exact ok_root_8_11_0_b29_b22
            · exact ok_root_8_11_0_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6822)
            · exact ok_root_8_11_0_b29_b24
            · exact ok_root_8_11_0_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6856)
            · exact ok_root_8_11_0_b29_b26
            · exact ok_root_8_11_0_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6890)
            · exact ok_root_8_11_0_b29_b28
            · exact ok_root_8_11_0_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6924)
            · exact ok_root_8_11_0_b29_b30
            · exact ok_root_8_11_0_b29_b31

private theorem ok_root_8_11_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.r T4_11.r T5_0.l suffix6957 = some suffix7047 := by decide +kernel

private theorem ok_root_8_11_0_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.l T5_0.r.l suffix7048 = some suffix7081 := by decide +kernel

private theorem ok_root_8_11_0_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.l T5_0.r.r suffix7081 = some suffix7114 := by decide +kernel

private theorem ok_root_8_11_0_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.r T5_0.r.l suffix7114 = some suffix7147 := by decide +kernel

private theorem ok_root_8_11_0_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.r T5_0.r.r suffix7147 = some suffix7180 := by decide +kernel

private theorem ok_root_8_11_0_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.l T5_0.r.l suffix7180 = some suffix7181 := by decide +kernel

private theorem ok_root_8_11_0_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.l T5_0.r.r suffix7181 = some suffix7214 := by decide +kernel

private theorem ok_root_8_11_0_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.r T5_0.r.l suffix7214 = some suffix7215 := by decide +kernel

private theorem ok_root_8_11_0_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.r T5_0.r.r suffix7215 = some suffix7248 := by decide +kernel

private theorem ok_root_8_11_0_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.l T5_0.r.l suffix7248 = some suffix7281 := by decide +kernel

private theorem ok_root_8_11_0_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.l T5_0.r.r suffix7281 = some suffix7314 := by decide +kernel

private theorem ok_root_8_11_0_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.r T5_0.r.l suffix7314 = some suffix7315 := by decide +kernel

private theorem ok_root_8_11_0_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.r T5_0.r.r suffix7315 = some suffix7348 := by decide +kernel

private theorem ok_root_8_11_0_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.l T5_0.r.l suffix7348 = some suffix7349 := by decide +kernel

private theorem ok_root_8_11_0_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.l T5_0.r.r suffix7349 = some suffix7382 := by decide +kernel

private theorem ok_root_8_11_0_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.r T5_0.r.l suffix7382 = some suffix7383 := by decide +kernel

private theorem ok_root_8_11_0_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.r T5_0.r.r suffix7383 = some suffix7416 := by decide +kernel

private theorem ok_root_8_11_0_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.l T5_0.r.l suffix7416 = some suffix7449 := by decide +kernel

private theorem ok_root_8_11_0_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.l T5_0.r.r suffix7449 = some suffix7482 := by decide +kernel

private theorem ok_root_8_11_0_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.r T5_0.r.l suffix7482 = some suffix7515 := by decide +kernel

private theorem ok_root_8_11_0_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.r T5_0.r.r suffix7515 = some suffix7548 := by decide +kernel

private theorem ok_root_8_11_0_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.l T5_0.r.l suffix7548 = some suffix7581 := by decide +kernel

private theorem ok_root_8_11_0_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.l T5_0.r.r suffix7581 = some suffix7614 := by decide +kernel

private theorem ok_root_8_11_0_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.r T5_0.r.l suffix7614 = some suffix7647 := by decide +kernel

private theorem ok_root_8_11_0_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.r T5_0.r.r suffix7647 = some suffix7680 := by decide +kernel

private theorem ok_root_8_11_0_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.l T5_0.r.l suffix7680 = some suffix7713 := by decide +kernel

private theorem ok_root_8_11_0_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.l T5_0.r.r suffix7713 = some suffix7746 := by decide +kernel

private theorem ok_root_8_11_0_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.r T5_0.r.l suffix7746 = some suffix7779 := by decide +kernel

private theorem ok_root_8_11_0_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.r T5_0.r.r suffix7779 = some suffix7812 := by decide +kernel

private theorem ok_root_8_11_0_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.l T5_0.r.l suffix7812 = some suffix7845 := by decide +kernel

private theorem ok_root_8_11_0_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.l T5_0.r.r suffix7845 = some suffix7878 := by decide +kernel

private theorem ok_root_8_11_0_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.r T5_0.r.l suffix7878 = some suffix7911 := by decide +kernel

private theorem ok_root_8_11_0_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.r T5_0.r.r suffix7911 = some suffix7944 := by decide +kernel

private theorem ok_root_8_11_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.r T4_11.r T5_0.r suffix7047 = some suffix7944 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_8.r T4_11.r T5_0.r suffix7048 = some suffix7944
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7416)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7248)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7081)
            · exact ok_root_8_11_0_b31_b0
            · exact ok_root_8_11_0_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7147)
            · exact ok_root_8_11_0_b31_b2
            · exact ok_root_8_11_0_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7181)
            · exact ok_root_8_11_0_b31_b4
            · exact ok_root_8_11_0_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7215)
            · exact ok_root_8_11_0_b31_b6
            · exact ok_root_8_11_0_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7281)
            · exact ok_root_8_11_0_b31_b8
            · exact ok_root_8_11_0_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7315)
            · exact ok_root_8_11_0_b31_b10
            · exact ok_root_8_11_0_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7349)
            · exact ok_root_8_11_0_b31_b12
            · exact ok_root_8_11_0_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7383)
            · exact ok_root_8_11_0_b31_b14
            · exact ok_root_8_11_0_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7680)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7449)
            · exact ok_root_8_11_0_b31_b16
            · exact ok_root_8_11_0_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7515)
            · exact ok_root_8_11_0_b31_b18
            · exact ok_root_8_11_0_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7581)
            · exact ok_root_8_11_0_b31_b20
            · exact ok_root_8_11_0_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7647)
            · exact ok_root_8_11_0_b31_b22
            · exact ok_root_8_11_0_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7713)
            · exact ok_root_8_11_0_b31_b24
            · exact ok_root_8_11_0_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7779)
            · exact ok_root_8_11_0_b31_b26
            · exact ok_root_8_11_0_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7845)
            · exact ok_root_8_11_0_b31_b28
            · exact ok_root_8_11_0_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7911)
            · exact ok_root_8_11_0_b31_b30
            · exact ok_root_8_11_0_b31_b31

private theorem ok_root_8_11_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_8.v).add T4_11.v).add T5_0.v) T1_8 T2_3 T3_8 T4_11 T5_0 suffix2754 = some suffix7944 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_3 T3_8 T4_11 T5_0 suffix2755 = some suffix7944
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3312)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3226)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3112)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2782)
            · exact ok_root_8_11_0_b0
            · exact ok_root_8_11_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
            · exact ok_root_8_11_0_b2
            · exact ok_root_8_11_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3113)
            · exact ok_root_8_11_0_b4
            · exact ok_root_8_11_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
            · exact ok_root_8_11_0_b6
            · exact ok_root_8_11_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3269)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3237)
            · exact ok_root_8_11_0_b8
            · exact ok_root_8_11_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
            · exact ok_root_8_11_0_b10
            · exact ok_root_8_11_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
            · exact ok_root_8_11_0_b12
            · exact ok_root_8_11_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
            · exact ok_root_8_11_0_b14
            · exact ok_root_8_11_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5114)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4625)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
            · exact ok_root_8_11_0_b16
            · exact ok_root_8_11_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4111)
            · exact ok_root_8_11_0_b18
            · exact ok_root_8_11_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4640)
            · exact ok_root_8_11_0_b20
            · exact ok_root_8_11_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4764)
            · exact ok_root_8_11_0_b22
            · exact ok_root_8_11_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5402)
            · exact ok_root_8_11_0_b24
            · exact ok_root_8_11_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5975)
            · exact ok_root_8_11_0_b26
            · exact ok_root_8_11_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6578)
            · exact ok_root_8_11_0_b28
            · exact ok_root_8_11_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7047)
            · exact ok_root_8_11_0_b30
            · exact ok_root_8_11_0_b31

private theorem ok_root_8_11_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.l T4_11.l T5_1.l suffix7945 = some suffix7952 := by decide +kernel

private theorem ok_root_8_11_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.l T4_11.l T5_1.r suffix7952 = some suffix7952 := by decide +kernel

private theorem ok_root_8_11_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.l T4_11.r T5_1.l suffix7952 = some suffix8043 := by decide +kernel

private theorem ok_root_8_11_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.l T4_11.r T5_1.r suffix8043 = some suffix8044 := by decide +kernel

private theorem ok_root_8_11_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.r T4_11.l T5_1.l suffix8044 = some suffix8047 := by decide +kernel

private theorem ok_root_8_11_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.r T4_11.l T5_1.r suffix8047 = some suffix8047 := by decide +kernel

private theorem ok_root_8_11_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.r T4_11.r T5_1.l suffix8047 = some suffix8129 := by decide +kernel

private theorem ok_root_8_11_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.r T4_11.r T5_1.r suffix8129 = some suffix8131 := by decide +kernel

private theorem ok_root_8_11_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.l T4_11.l T5_1.l suffix8131 = some suffix8135 := by decide +kernel

private theorem ok_root_8_11_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.l T4_11.l T5_1.r suffix8135 = some suffix8135 := by decide +kernel

private theorem ok_root_8_11_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.l T4_11.r T5_1.l suffix8135 = some suffix8152 := by decide +kernel

private theorem ok_root_8_11_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.l T4_11.r T5_1.r suffix8152 = some suffix8152 := by decide +kernel

private theorem ok_root_8_11_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.r T4_11.l T5_1.l suffix8152 = some suffix8153 := by decide +kernel

private theorem ok_root_8_11_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.r T4_11.l T5_1.r suffix8153 = some suffix8153 := by decide +kernel

private theorem ok_root_8_11_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.r T4_11.r T5_1.l suffix8153 = some suffix8228 := by decide +kernel

private theorem ok_root_8_11_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.r T4_11.r T5_1.r suffix8228 = some suffix8231 := by decide +kernel

private theorem ok_root_8_11_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.l T4_11.l T5_1.l suffix8231 = some suffix8304 := by decide +kernel

private theorem ok_root_8_11_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.l T4_11.l T5_1.r suffix8304 = some suffix8305 := by decide +kernel

private theorem ok_root_8_11_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.l T4_11.r T5_1.l suffix8305 = some suffix8506 := by decide +kernel

private theorem ok_root_8_11_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.l T4_11.r T5_1.r suffix8506 = some suffix8509 := by decide +kernel

private theorem ok_root_8_11_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.r T4_11.l T5_1.l suffix8509 = some suffix8518 := by decide +kernel

private theorem ok_root_8_11_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.r T4_11.l T5_1.r suffix8518 = some suffix8518 := by decide +kernel

private theorem ok_root_8_11_1_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_11.r.l T5_1.l.l suffix8519 = some suffix8520 := by decide +kernel

private theorem ok_root_8_11_1_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_11.r.l T5_1.l.r suffix8520 = some suffix8521 := by decide +kernel

private theorem ok_root_8_11_1_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_11.r.r T5_1.l.l suffix8521 = some suffix8522 := by decide +kernel

private theorem ok_root_8_11_1_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_11.r.r T5_1.l.r suffix8522 = some suffix8523 := by decide +kernel

private theorem ok_root_8_11_1_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_11.r.l T5_1.l.l suffix8523 = some suffix8524 := by decide +kernel

private theorem ok_root_8_11_1_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_11.r.l T5_1.l.r suffix8524 = some suffix8524 := by decide +kernel

private theorem ok_root_8_11_1_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_11.r.r T5_1.l.l suffix8524 = some suffix8525 := by decide +kernel

private theorem ok_root_8_11_1_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_11.r.r T5_1.l.r suffix8525 = some suffix8526 := by decide +kernel

private theorem ok_root_8_11_1_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_11.r.l T5_1.l.l suffix8526 = some suffix8559 := by decide +kernel

private theorem ok_root_8_11_1_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_11.r.l T5_1.l.r suffix8559 = some suffix8560 := by decide +kernel

private theorem ok_root_8_11_1_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_11.r.r T5_1.l.l suffix8560 = some suffix8593 := by decide +kernel

private theorem ok_root_8_11_1_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_11.r.r T5_1.l.r suffix8593 = some suffix8620 := by decide +kernel

private theorem ok_root_8_11_1_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_11.r.l T5_1.l.l suffix8620 = some suffix8621 := by decide +kernel

private theorem ok_root_8_11_1_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_11.r.l T5_1.l.r suffix8621 = some suffix8622 := by decide +kernel

private theorem ok_root_8_11_1_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_11.r.r T5_1.l.l suffix8622 = some suffix8655 := by decide +kernel

private theorem ok_root_8_11_1_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_11.r.r T5_1.l.r suffix8655 = some suffix8675 := by decide +kernel

private theorem ok_root_8_11_1_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_11.r.l T5_1.l.l suffix8675 = some suffix8676 := by decide +kernel

private theorem ok_root_8_11_1_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_11.r.l T5_1.l.r suffix8676 = some suffix8677 := by decide +kernel

private theorem ok_root_8_11_1_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_11.r.r T5_1.l.l suffix8677 = some suffix8678 := by decide +kernel

private theorem ok_root_8_11_1_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_11.r.r T5_1.l.r suffix8678 = some suffix8679 := by decide +kernel

private theorem ok_root_8_11_1_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_11.r.l T5_1.l.l suffix8679 = some suffix8680 := by decide +kernel

private theorem ok_root_8_11_1_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_11.r.l T5_1.l.r suffix8680 = some suffix8680 := by decide +kernel

private theorem ok_root_8_11_1_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_11.r.r T5_1.l.l suffix8680 = some suffix8681 := by decide +kernel

private theorem ok_root_8_11_1_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_11.r.r T5_1.l.r suffix8681 = some suffix8681 := by decide +kernel

private theorem ok_root_8_11_1_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_11.r.l T5_1.l.l suffix8681 = some suffix8713 := by decide +kernel

private theorem ok_root_8_11_1_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_11.r.l T5_1.l.r suffix8713 = some suffix8714 := by decide +kernel

private theorem ok_root_8_11_1_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_11.r.r T5_1.l.l suffix8714 = some suffix8747 := by decide +kernel

private theorem ok_root_8_11_1_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_11.r.r T5_1.l.r suffix8747 = some suffix8772 := by decide +kernel

private theorem ok_root_8_11_1_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_11.r.l T5_1.l.l suffix8772 = some suffix8773 := by decide +kernel

private theorem ok_root_8_11_1_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_11.r.l T5_1.l.r suffix8773 = some suffix8774 := by decide +kernel

private theorem ok_root_8_11_1_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_11.r.r T5_1.l.l suffix8774 = some suffix8806 := by decide +kernel

private theorem ok_root_8_11_1_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_11.r.r T5_1.l.r suffix8806 = some suffix8807 := by decide +kernel

private theorem ok_root_8_11_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.r T4_11.r T5_1.l suffix8518 = some suffix8807 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.l T3_8.r T4_11.r T5_1.l suffix8519 = some suffix8807
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8675)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8526)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8523)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8520)
            · exact ok_root_8_11_1_b22_b0
            · exact ok_root_8_11_1_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8522)
            · exact ok_root_8_11_1_b22_b2
            · exact ok_root_8_11_1_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8524)
            · exact ok_root_8_11_1_b22_b4
            · exact ok_root_8_11_1_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8525)
            · exact ok_root_8_11_1_b22_b6
            · exact ok_root_8_11_1_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8620)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8559)
            · exact ok_root_8_11_1_b22_b8
            · exact ok_root_8_11_1_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8593)
            · exact ok_root_8_11_1_b22_b10
            · exact ok_root_8_11_1_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8621)
            · exact ok_root_8_11_1_b22_b12
            · exact ok_root_8_11_1_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8655)
            · exact ok_root_8_11_1_b22_b14
            · exact ok_root_8_11_1_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8681)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8676)
            · exact ok_root_8_11_1_b22_b16
            · exact ok_root_8_11_1_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8678)
            · exact ok_root_8_11_1_b22_b18
            · exact ok_root_8_11_1_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8680)
            · exact ok_root_8_11_1_b22_b20
            · exact ok_root_8_11_1_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8681)
            · exact ok_root_8_11_1_b22_b22
            · exact ok_root_8_11_1_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8772)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8713)
            · exact ok_root_8_11_1_b22_b24
            · exact ok_root_8_11_1_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8747)
            · exact ok_root_8_11_1_b22_b26
            · exact ok_root_8_11_1_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8773)
            · exact ok_root_8_11_1_b22_b28
            · exact ok_root_8_11_1_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8806)
            · exact ok_root_8_11_1_b22_b30
            · exact ok_root_8_11_1_b22_b31

private theorem ok_root_8_11_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.r T4_11.r T5_1.r suffix8807 = some suffix8812 := by decide +kernel

private theorem ok_root_8_11_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.l T4_11.l T5_1.l suffix8812 = some suffix8876 := by decide +kernel

private theorem ok_root_8_11_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.l T4_11.l T5_1.r suffix8876 = some suffix8877 := by decide +kernel

private theorem ok_root_8_11_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.l T4_11.r T5_1.l suffix8877 = some suffix9131 := by decide +kernel

private theorem ok_root_8_11_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.l T4_11.r T5_1.r suffix9131 = some suffix9132 := by decide +kernel

private theorem ok_root_8_11_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.r T4_11.l T5_1.l suffix9132 = some suffix9149 := by decide +kernel

private theorem ok_root_8_11_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.r T4_11.l T5_1.r suffix9149 = some suffix9150 := by decide +kernel

private theorem ok_root_8_11_1_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.l suffix9151 = some suffix9184 := by decide +kernel

private theorem ok_root_8_11_1_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.r suffix9184 = some suffix9185 := by decide +kernel

private theorem ok_root_8_11_1_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.l suffix9185 = some suffix9218 := by decide +kernel

private theorem ok_root_8_11_1_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.r suffix9218 = some suffix9249 := by decide +kernel

private theorem ok_root_8_11_1_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.l suffix9249 = some suffix9281 := by decide +kernel

private theorem ok_root_8_11_1_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.r suffix9281 = some suffix9282 := by decide +kernel

private theorem ok_root_8_11_1_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.l suffix9282 = some suffix9315 := by decide +kernel

private theorem ok_root_8_11_1_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.r suffix9315 = some suffix9347 := by decide +kernel

private theorem ok_root_8_11_1_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.l suffix9347 = some suffix9379 := by decide +kernel

private theorem ok_root_8_11_1_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.r suffix9379 = some suffix9380 := by decide +kernel

private theorem ok_root_8_11_1_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.l suffix9380 = some suffix9411 := by decide +kernel

private theorem ok_root_8_11_1_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.r suffix9411 = some suffix9428 := by decide +kernel

private theorem ok_root_8_11_1_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.l suffix9428 = some suffix9460 := by decide +kernel

private theorem ok_root_8_11_1_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.r suffix9460 = some suffix9461 := by decide +kernel

private theorem ok_root_8_11_1_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.l suffix9461 = some suffix9494 := by decide +kernel

private theorem ok_root_8_11_1_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.r suffix9494 = some suffix9525 := by decide +kernel

private theorem ok_root_8_11_1_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.l suffix9525 = some suffix9558 := by decide +kernel

private theorem ok_root_8_11_1_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.r suffix9558 = some suffix9583 := by decide +kernel

private theorem ok_root_8_11_1_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.l suffix9583 = some suffix9616 := by decide +kernel

private theorem ok_root_8_11_1_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.r suffix9616 = some suffix9649 := by decide +kernel

private theorem ok_root_8_11_1_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.l suffix9649 = some suffix9682 := by decide +kernel

private theorem ok_root_8_11_1_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.r suffix9682 = some suffix9683 := by decide +kernel

private theorem ok_root_8_11_1_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.l suffix9683 = some suffix9716 := by decide +kernel

private theorem ok_root_8_11_1_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.r suffix9716 = some suffix9749 := by decide +kernel

private theorem ok_root_8_11_1_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.l suffix9749 = some suffix9782 := by decide +kernel

private theorem ok_root_8_11_1_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.r suffix9782 = some suffix9783 := by decide +kernel

private theorem ok_root_8_11_1_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.l suffix9783 = some suffix9816 := by decide +kernel

private theorem ok_root_8_11_1_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.r suffix9816 = some suffix9849 := by decide +kernel

private theorem ok_root_8_11_1_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.l suffix9849 = some suffix9882 := by decide +kernel

private theorem ok_root_8_11_1_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.r suffix9882 = some suffix9883 := by decide +kernel

private theorem ok_root_8_11_1_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.l suffix9883 = some suffix9916 := by decide +kernel

private theorem ok_root_8_11_1_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.r suffix9916 = some suffix9949 := by decide +kernel

private theorem ok_root_8_11_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.r T4_11.r T5_1.l suffix9150 = some suffix9949 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_8.r T4_11.r T5_1.l suffix9151 = some suffix9949
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9525)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9347)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9184)
            · exact ok_root_8_11_1_b30_b0
            · exact ok_root_8_11_1_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9218)
            · exact ok_root_8_11_1_b30_b2
            · exact ok_root_8_11_1_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
            · exact ok_root_8_11_1_b30_b4
            · exact ok_root_8_11_1_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9315)
            · exact ok_root_8_11_1_b30_b6
            · exact ok_root_8_11_1_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9428)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9379)
            · exact ok_root_8_11_1_b30_b8
            · exact ok_root_8_11_1_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9411)
            · exact ok_root_8_11_1_b30_b10
            · exact ok_root_8_11_1_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9460)
            · exact ok_root_8_11_1_b30_b12
            · exact ok_root_8_11_1_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9494)
            · exact ok_root_8_11_1_b30_b14
            · exact ok_root_8_11_1_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9558)
            · exact ok_root_8_11_1_b30_b16
            · exact ok_root_8_11_1_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
            · exact ok_root_8_11_1_b30_b18
            · exact ok_root_8_11_1_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9682)
            · exact ok_root_8_11_1_b30_b20
            · exact ok_root_8_11_1_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9716)
            · exact ok_root_8_11_1_b30_b22
            · exact ok_root_8_11_1_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9849)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9782)
            · exact ok_root_8_11_1_b30_b24
            · exact ok_root_8_11_1_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
            · exact ok_root_8_11_1_b30_b26
            · exact ok_root_8_11_1_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9882)
            · exact ok_root_8_11_1_b30_b28
            · exact ok_root_8_11_1_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9916)
            · exact ok_root_8_11_1_b30_b30
            · exact ok_root_8_11_1_b30_b31

private theorem ok_root_8_11_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.r T4_11.r T5_1.r suffix9949 = some suffix9962 := by decide +kernel

private theorem ok_root_8_11_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_8.v).add T4_11.v).add T5_1.v) T1_8 T2_3 T3_8 T4_11 T5_1 suffix7944 = some suffix9962 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_3 T3_8 T4_11 T5_1 suffix7945 = some suffix9962
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8231)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8131)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
            · exact ok_root_8_11_1_b0
            · exact ok_root_8_11_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8043)
            · exact ok_root_8_11_1_b2
            · exact ok_root_8_11_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
            · exact ok_root_8_11_1_b4
            · exact ok_root_8_11_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8129)
            · exact ok_root_8_11_1_b6
            · exact ok_root_8_11_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8135)
            · exact ok_root_8_11_1_b8
            · exact ok_root_8_11_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8152)
            · exact ok_root_8_11_1_b10
            · exact ok_root_8_11_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8153)
            · exact ok_root_8_11_1_b12
            · exact ok_root_8_11_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8228)
            · exact ok_root_8_11_1_b14
            · exact ok_root_8_11_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8812)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8304)
            · exact ok_root_8_11_1_b16
            · exact ok_root_8_11_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
            · exact ok_root_8_11_1_b18
            · exact ok_root_8_11_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8518)
            · exact ok_root_8_11_1_b20
            · exact ok_root_8_11_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8807)
            · exact ok_root_8_11_1_b22
            · exact ok_root_8_11_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8876)
            · exact ok_root_8_11_1_b24
            · exact ok_root_8_11_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9131)
            · exact ok_root_8_11_1_b26
            · exact ok_root_8_11_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9149)
            · exact ok_root_8_11_1_b28
            · exact ok_root_8_11_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9949)
            · exact ok_root_8_11_1_b30
            · exact ok_root_8_11_1_b31

private theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix9962 = some suffix9963 := by decide +kernel

private theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix9963 = some suffix9963 := by decide +kernel

private theorem ok_root_8_11_4 : run_root_8_11 T5_4 suffix9963 = some suffix9963 := by decide +kernel

private theorem ok_root_8_11_5 : run_root_8_11 T5_5 suffix9963 = some suffix9963 := by decide +kernel

private theorem ok_root_8_11_6 : run_root_8_11 T5_6 suffix9963 = some suffix9963 := by decide +kernel

private theorem ok_root_8_11_7 : run_root_8_11 T5_7 suffix9963 = some suffix9963 := by decide +kernel

private theorem ok_root_8_11_8 : run_root_8_11 T5_8 suffix9963 = some suffix9963 := by decide +kernel

private theorem ok_root_8_11_9 : run_root_8_11 T5_9 suffix9963 = some suffix9963 := by decide +kernel

private theorem ok_root_8_11_10 : run_root_8_11 T5_10 suffix9963 = some suffix9963 := by decide +kernel

private theorem ok_root_8_11_11 : run_root_8_11 T5_11 suffix9963 = some suffix9973 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix2754 = some suffix9973 := by
  have h12 : allH [] run_root_8_11 suffix9973 = some suffix9973 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix336 = some suffix9973 := by
  have h12 : allH [] run_root_8 suffix9973 = some suffix9973 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_3.v).add T3_9.v).add v.v) T1_8 T2_3 T3_9 v L5

private noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_9.v).add T4_0.v).add v.v) T1_8 T2_3 T3_9 T4_0 v

private theorem ok_root_9_0_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.l T4_0.l T5_0.l suffix9974 = some suffix9974 := by decide +kernel

private theorem ok_root_9_0_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.l T4_0.l T5_0.r suffix9974 = some suffix9975 := by decide +kernel

private theorem ok_root_9_0_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.l T4_0.r T5_0.l suffix9975 = some suffix9975 := by decide +kernel

private theorem ok_root_9_0_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.l T4_0.r T5_0.r suffix9975 = some suffix9976 := by decide +kernel

private theorem ok_root_9_0_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.r T4_0.l T5_0.l suffix9976 = some suffix9976 := by decide +kernel

private theorem ok_root_9_0_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.r T4_0.l T5_0.r suffix9976 = some suffix9976 := by decide +kernel

private theorem ok_root_9_0_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.r T4_0.r T5_0.l suffix9976 = some suffix9976 := by decide +kernel

private theorem ok_root_9_0_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.r T4_0.r T5_0.r suffix9976 = some suffix9976 := by decide +kernel

private theorem ok_root_9_0_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.l T4_0.l T5_0.l suffix9976 = some suffix9977 := by decide +kernel

private theorem ok_root_9_0_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.l T4_0.l T5_0.r suffix9977 = some suffix9992 := by decide +kernel

private theorem ok_root_9_0_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.l T4_0.r T5_0.l suffix9992 = some suffix9992 := by decide +kernel

private theorem ok_root_9_0_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.l T4_0.r T5_0.r suffix9992 = some suffix9993 := by decide +kernel

private theorem ok_root_9_0_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.r T4_0.l T5_0.l suffix9993 = some suffix9993 := by decide +kernel

private theorem ok_root_9_0_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.r T4_0.l T5_0.r suffix9993 = some suffix9994 := by decide +kernel

private theorem ok_root_9_0_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.r T4_0.r T5_0.l suffix9994 = some suffix9994 := by decide +kernel

private theorem ok_root_9_0_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.r T4_0.r T5_0.r suffix9994 = some suffix9995 := by decide +kernel

private theorem ok_root_9_0_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_9.l T4_0.l T5_0.l suffix9995 = some suffix9995 := by decide +kernel

private theorem ok_root_9_0_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.l T3_9.l T4_0.l T5_0.r suffix9995 = some suffix10005 := by decide +kernel

private theorem ok_root_9_0_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.l T3_9.l T4_0.r T5_0.l suffix10005 = some suffix10005 := by decide +kernel

private theorem ok_root_9_0_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.l T3_9.l T4_0.r T5_0.r suffix10005 = some suffix10006 := by decide +kernel

private theorem ok_root_9_0_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_9.r T4_0.l T5_0.l suffix10006 = some suffix10006 := by decide +kernel

private theorem ok_root_9_0_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.l T3_9.r T4_0.l T5_0.r suffix10006 = some suffix10007 := by decide +kernel

private theorem ok_root_9_0_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.l T3_9.r T4_0.r T5_0.l suffix10007 = some suffix10007 := by decide +kernel

private theorem ok_root_9_0_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.l T3_9.r T4_0.r T5_0.r suffix10007 = some suffix10007 := by decide +kernel

private theorem ok_root_9_0_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_9.l T4_0.l T5_0.l suffix10007 = some suffix10008 := by decide +kernel

private theorem ok_root_9_0_0_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_0.l.l T5_0.r.l suffix10009 = some suffix10010 := by decide +kernel

private theorem ok_root_9_0_0_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_0.l.l T5_0.r.r suffix10010 = some suffix10043 := by decide +kernel

private theorem ok_root_9_0_0_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_0.l.r T5_0.r.l suffix10043 = some suffix10044 := by decide +kernel

private theorem ok_root_9_0_0_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_0.l.r T5_0.r.r suffix10044 = some suffix10069 := by decide +kernel

private theorem ok_root_9_0_0_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_0.l.l T5_0.r.l suffix10069 = some suffix10070 := by decide +kernel

private theorem ok_root_9_0_0_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_0.l.l T5_0.r.r suffix10070 = some suffix10071 := by decide +kernel

private theorem ok_root_9_0_0_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_0.l.r T5_0.r.l suffix10071 = some suffix10072 := by decide +kernel

private theorem ok_root_9_0_0_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_0.l.r T5_0.r.r suffix10072 = some suffix10073 := by decide +kernel

private theorem ok_root_9_0_0_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_0.l.l T5_0.r.l suffix10073 = some suffix10074 := by decide +kernel

private theorem ok_root_9_0_0_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_0.l.l T5_0.r.r suffix10074 = some suffix10107 := by decide +kernel

private theorem ok_root_9_0_0_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_0.l.r T5_0.r.l suffix10107 = some suffix10108 := by decide +kernel

private theorem ok_root_9_0_0_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_0.l.r T5_0.r.r suffix10108 = some suffix10140 := by decide +kernel

private theorem ok_root_9_0_0_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_0.l.l T5_0.r.l suffix10140 = some suffix10141 := by decide +kernel

private theorem ok_root_9_0_0_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_0.l.l T5_0.r.r suffix10141 = some suffix10142 := by decide +kernel

private theorem ok_root_9_0_0_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_0.l.r T5_0.r.l suffix10142 = some suffix10143 := by decide +kernel

private theorem ok_root_9_0_0_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_0.l.r T5_0.r.r suffix10143 = some suffix10144 := by decide +kernel

private theorem ok_root_9_0_0_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_0.l.l T5_0.r.l suffix10144 = some suffix10145 := by decide +kernel

private theorem ok_root_9_0_0_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_0.l.l T5_0.r.r suffix10145 = some suffix10178 := by decide +kernel

private theorem ok_root_9_0_0_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_0.l.r T5_0.r.l suffix10178 = some suffix10179 := by decide +kernel

private theorem ok_root_9_0_0_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_0.l.r T5_0.r.r suffix10179 = some suffix10208 := by decide +kernel

private theorem ok_root_9_0_0_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_0.l.l T5_0.r.l suffix10208 = some suffix10209 := by decide +kernel

private theorem ok_root_9_0_0_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_0.l.l T5_0.r.r suffix10209 = some suffix10210 := by decide +kernel

private theorem ok_root_9_0_0_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_0.l.r T5_0.r.l suffix10210 = some suffix10211 := by decide +kernel

private theorem ok_root_9_0_0_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_0.l.r T5_0.r.r suffix10211 = some suffix10212 := by decide +kernel

private theorem ok_root_9_0_0_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_0.l.l T5_0.r.l suffix10212 = some suffix10213 := by decide +kernel

private theorem ok_root_9_0_0_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_0.l.l T5_0.r.r suffix10213 = some suffix10246 := by decide +kernel

private theorem ok_root_9_0_0_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_0.l.r T5_0.r.l suffix10246 = some suffix10247 := by decide +kernel

private theorem ok_root_9_0_0_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_0.l.r T5_0.r.r suffix10247 = some suffix10280 := by decide +kernel

private theorem ok_root_9_0_0_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_0.l.l T5_0.r.l suffix10280 = some suffix10281 := by decide +kernel

private theorem ok_root_9_0_0_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_0.l.l T5_0.r.r suffix10281 = some suffix10314 := by decide +kernel

private theorem ok_root_9_0_0_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_0.l.r T5_0.r.l suffix10314 = some suffix10315 := by decide +kernel

private theorem ok_root_9_0_0_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_0.l.r T5_0.r.r suffix10315 = some suffix10347 := by decide +kernel

private theorem ok_root_9_0_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.l T4_0.l T5_0.r suffix10008 = some suffix10347 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_9.l T4_0.l T5_0.r suffix10009 = some suffix10347
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10144)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10073)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10010)
            · exact ok_root_9_0_0_b25_b0
            · exact ok_root_9_0_0_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10044)
            · exact ok_root_9_0_0_b25_b2
            · exact ok_root_9_0_0_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
            · exact ok_root_9_0_0_b25_b4
            · exact ok_root_9_0_0_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
            · exact ok_root_9_0_0_b25_b6
            · exact ok_root_9_0_0_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10074)
            · exact ok_root_9_0_0_b25_b8
            · exact ok_root_9_0_0_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10108)
            · exact ok_root_9_0_0_b25_b10
            · exact ok_root_9_0_0_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
            · exact ok_root_9_0_0_b25_b12
            · exact ok_root_9_0_0_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
            · exact ok_root_9_0_0_b25_b14
            · exact ok_root_9_0_0_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10212)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10208)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10145)
            · exact ok_root_9_0_0_b25_b16
            · exact ok_root_9_0_0_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10179)
            · exact ok_root_9_0_0_b25_b18
            · exact ok_root_9_0_0_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10209)
            · exact ok_root_9_0_0_b25_b20
            · exact ok_root_9_0_0_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10211)
            · exact ok_root_9_0_0_b25_b22
            · exact ok_root_9_0_0_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10213)
            · exact ok_root_9_0_0_b25_b24
            · exact ok_root_9_0_0_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10247)
            · exact ok_root_9_0_0_b25_b26
            · exact ok_root_9_0_0_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10281)
            · exact ok_root_9_0_0_b25_b28
            · exact ok_root_9_0_0_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10315)
            · exact ok_root_9_0_0_b25_b30
            · exact ok_root_9_0_0_b25_b31

private theorem ok_root_9_0_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_9.l T4_0.r T5_0.l suffix10347 = some suffix10347 := by decide +kernel

private theorem ok_root_9_0_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.l T4_0.r T5_0.r suffix10347 = some suffix10357 := by decide +kernel

private theorem ok_root_9_0_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_9.r T4_0.l T5_0.l suffix10357 = some suffix10358 := by decide +kernel

private theorem ok_root_9_0_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.r T4_0.l T5_0.r suffix10358 = some suffix10369 := by decide +kernel

private theorem ok_root_9_0_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_9.r T4_0.r T5_0.l suffix10369 = some suffix10369 := by decide +kernel

private theorem ok_root_9_0_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.r T4_0.r T5_0.r suffix10369 = some suffix10372 := by decide +kernel

private theorem ok_root_9_0_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_9.v).add T4_0.v).add T5_0.v) T1_8 T2_3 T3_9 T4_0 T5_0 suffix9973 = some suffix10372 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_3 T3_9 T4_0 T5_0 suffix9974 = some suffix10372
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9995)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
            · exact ok_root_9_0_0_b0
            · exact ok_root_9_0_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9975)
            · exact ok_root_9_0_0_b2
            · exact ok_root_9_0_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
            · exact ok_root_9_0_0_b4
            · exact ok_root_9_0_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
            · exact ok_root_9_0_0_b6
            · exact ok_root_9_0_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9993)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9977)
            · exact ok_root_9_0_0_b8
            · exact ok_root_9_0_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9992)
            · exact ok_root_9_0_0_b10
            · exact ok_root_9_0_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9993)
            · exact ok_root_9_0_0_b12
            · exact ok_root_9_0_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9994)
            · exact ok_root_9_0_0_b14
            · exact ok_root_9_0_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10007)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10006)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9995)
            · exact ok_root_9_0_0_b16
            · exact ok_root_9_0_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10005)
            · exact ok_root_9_0_0_b18
            · exact ok_root_9_0_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10007)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10006)
            · exact ok_root_9_0_0_b20
            · exact ok_root_9_0_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10007)
            · exact ok_root_9_0_0_b22
            · exact ok_root_9_0_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10357)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10008)
            · exact ok_root_9_0_0_b24
            · exact ok_root_9_0_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10347)
            · exact ok_root_9_0_0_b26
            · exact ok_root_9_0_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10358)
            · exact ok_root_9_0_0_b28
            · exact ok_root_9_0_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10369)
            · exact ok_root_9_0_0_b30
            · exact ok_root_9_0_0_b31

private theorem ok_root_9_0_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.l T4_0.l T5_1.l suffix10373 = some suffix10384 := by decide +kernel

private theorem ok_root_9_0_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.l T4_0.l T5_1.r suffix10384 = some suffix10386 := by decide +kernel

private theorem ok_root_9_0_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.l T4_0.r T5_1.l suffix10386 = some suffix10387 := by decide +kernel

private theorem ok_root_9_0_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.l T4_0.r T5_1.r suffix10387 = some suffix10388 := by decide +kernel

private theorem ok_root_9_0_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.r T4_0.l T5_1.l suffix10388 = some suffix10389 := by decide +kernel

private theorem ok_root_9_0_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.r T4_0.l T5_1.r suffix10389 = some suffix10389 := by decide +kernel

private theorem ok_root_9_0_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.r T4_0.r T5_1.l suffix10389 = some suffix10390 := by decide +kernel

private theorem ok_root_9_0_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.r T4_0.r T5_1.r suffix10390 = some suffix10391 := by decide +kernel

private theorem ok_root_9_0_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.l T4_0.l T5_1.l suffix10391 = some suffix10413 := by decide +kernel

private theorem ok_root_9_0_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.l T4_0.l T5_1.r suffix10413 = some suffix10420 := by decide +kernel

private theorem ok_root_9_0_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.l T4_0.r T5_1.l suffix10420 = some suffix10429 := by decide +kernel

private theorem ok_root_9_0_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.l T4_0.r T5_1.r suffix10429 = some suffix10430 := by decide +kernel

private theorem ok_root_9_0_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.r T4_0.l T5_1.l suffix10430 = some suffix10434 := by decide +kernel

private theorem ok_root_9_0_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.r T4_0.l T5_1.r suffix10434 = some suffix10435 := by decide +kernel

private theorem ok_root_9_0_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.r T4_0.r T5_1.l suffix10435 = some suffix10438 := by decide +kernel

private theorem ok_root_9_0_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.r T4_0.r T5_1.r suffix10438 = some suffix10439 := by decide +kernel

private theorem ok_root_9_0_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.l T4_0.l T5_1.l suffix10439 = some suffix10457 := by decide +kernel

private theorem ok_root_9_0_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.l T4_0.l T5_1.r suffix10457 = some suffix10462 := by decide +kernel

private theorem ok_root_9_0_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.l T4_0.r T5_1.l suffix10462 = some suffix10468 := by decide +kernel

private theorem ok_root_9_0_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.l T4_0.r T5_1.r suffix10468 = some suffix10469 := by decide +kernel

private theorem ok_root_9_0_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.r T4_0.l T5_1.l suffix10469 = some suffix10470 := by decide +kernel

private theorem ok_root_9_0_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.r T4_0.l T5_1.r suffix10470 = some suffix10470 := by decide +kernel

private theorem ok_root_9_0_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.r T4_0.r T5_1.l suffix10470 = some suffix10471 := by decide +kernel

private theorem ok_root_9_0_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.r T4_0.r T5_1.r suffix10471 = some suffix10472 := by decide +kernel

private theorem ok_root_9_0_1_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_0.l.l T5_1.l.l suffix10473 = some suffix10506 := by decide +kernel

private theorem ok_root_9_0_1_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_0.l.l T5_1.l.r suffix10506 = some suffix10538 := by decide +kernel

private theorem ok_root_9_0_1_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_0.l.r T5_1.l.l suffix10538 = some suffix10571 := by decide +kernel

private theorem ok_root_9_0_1_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_0.l.r T5_1.l.r suffix10571 = some suffix10604 := by decide +kernel

private theorem ok_root_9_0_1_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_0.l.l T5_1.l.l suffix10604 = some suffix10605 := by decide +kernel

private theorem ok_root_9_0_1_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_0.l.l T5_1.l.r suffix10605 = some suffix10606 := by decide +kernel

private theorem ok_root_9_0_1_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_0.l.r T5_1.l.l suffix10606 = some suffix10629 := by decide +kernel

private theorem ok_root_9_0_1_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_0.l.r T5_1.l.r suffix10629 = some suffix10650 := by decide +kernel

private theorem ok_root_9_0_1_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_0.l.l T5_1.l.l suffix10650 = some suffix10683 := by decide +kernel

private theorem ok_root_9_0_1_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_0.l.l T5_1.l.r suffix10683 = some suffix10716 := by decide +kernel

private theorem ok_root_9_0_1_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_0.l.r T5_1.l.l suffix10716 = some suffix10749 := by decide +kernel

private theorem ok_root_9_0_1_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_0.l.r T5_1.l.r suffix10749 = some suffix10782 := by decide +kernel

private theorem ok_root_9_0_1_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_0.l.l T5_1.l.l suffix10782 = some suffix10815 := by decide +kernel

private theorem ok_root_9_0_1_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_0.l.l T5_1.l.r suffix10815 = some suffix10836 := by decide +kernel

private theorem ok_root_9_0_1_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_0.l.r T5_1.l.l suffix10836 = some suffix10869 := by decide +kernel

private theorem ok_root_9_0_1_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_0.l.r T5_1.l.r suffix10869 = some suffix10900 := by decide +kernel

private theorem ok_root_9_0_1_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_0.l.l T5_1.l.l suffix10900 = some suffix10933 := by decide +kernel

private theorem ok_root_9_0_1_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_0.l.l T5_1.l.r suffix10933 = some suffix10966 := by decide +kernel

private theorem ok_root_9_0_1_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_0.l.r T5_1.l.l suffix10966 = some suffix10999 := by decide +kernel

private theorem ok_root_9_0_1_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_0.l.r T5_1.l.r suffix10999 = some suffix11032 := by decide +kernel

private theorem ok_root_9_0_1_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_0.l.l T5_1.l.l suffix11032 = some suffix11033 := by decide +kernel

private theorem ok_root_9_0_1_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_0.l.l T5_1.l.r suffix11033 = some suffix11034 := by decide +kernel

private theorem ok_root_9_0_1_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_0.l.r T5_1.l.l suffix11034 = some suffix11035 := by decide +kernel

private theorem ok_root_9_0_1_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_0.l.r T5_1.l.r suffix11035 = some suffix11058 := by decide +kernel

private theorem ok_root_9_0_1_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_0.l.l T5_1.l.l suffix11058 = some suffix11091 := by decide +kernel

private theorem ok_root_9_0_1_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_0.l.l T5_1.l.r suffix11091 = some suffix11124 := by decide +kernel

private theorem ok_root_9_0_1_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_0.l.r T5_1.l.l suffix11124 = some suffix11157 := by decide +kernel

private theorem ok_root_9_0_1_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_0.l.r T5_1.l.r suffix11157 = some suffix11190 := by decide +kernel

private theorem ok_root_9_0_1_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_0.l.l T5_1.l.l suffix11190 = some suffix11223 := by decide +kernel

private theorem ok_root_9_0_1_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_0.l.l T5_1.l.r suffix11223 = some suffix11254 := by decide +kernel

private theorem ok_root_9_0_1_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_0.l.r T5_1.l.l suffix11254 = some suffix11287 := by decide +kernel

private theorem ok_root_9_0_1_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_0.l.r T5_1.l.r suffix11287 = some suffix11320 := by decide +kernel

private theorem ok_root_9_0_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.l T4_0.l T5_1.l suffix10472 = some suffix11320 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_9.l T4_0.l T5_1.l suffix10473 = some suffix11320
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10900)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10650)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10506)
            · exact ok_root_9_0_1_b24_b0
            · exact ok_root_9_0_1_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10571)
            · exact ok_root_9_0_1_b24_b2
            · exact ok_root_9_0_1_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10605)
            · exact ok_root_9_0_1_b24_b4
            · exact ok_root_9_0_1_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10629)
            · exact ok_root_9_0_1_b24_b6
            · exact ok_root_9_0_1_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10782)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10683)
            · exact ok_root_9_0_1_b24_b8
            · exact ok_root_9_0_1_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10749)
            · exact ok_root_9_0_1_b24_b10
            · exact ok_root_9_0_1_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10815)
            · exact ok_root_9_0_1_b24_b12
            · exact ok_root_9_0_1_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10869)
            · exact ok_root_9_0_1_b24_b14
            · exact ok_root_9_0_1_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11058)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10933)
            · exact ok_root_9_0_1_b24_b16
            · exact ok_root_9_0_1_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10999)
            · exact ok_root_9_0_1_b24_b18
            · exact ok_root_9_0_1_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11033)
            · exact ok_root_9_0_1_b24_b20
            · exact ok_root_9_0_1_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11035)
            · exact ok_root_9_0_1_b24_b22
            · exact ok_root_9_0_1_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11190)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11091)
            · exact ok_root_9_0_1_b24_b24
            · exact ok_root_9_0_1_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11157)
            · exact ok_root_9_0_1_b24_b26
            · exact ok_root_9_0_1_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11223)
            · exact ok_root_9_0_1_b24_b28
            · exact ok_root_9_0_1_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11287)
            · exact ok_root_9_0_1_b24_b30
            · exact ok_root_9_0_1_b24_b31

private theorem ok_root_9_0_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.l T4_0.l T5_1.r suffix11320 = some suffix11529 := by decide +kernel

private theorem ok_root_9_0_1_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_0.r.l T5_1.l.l suffix11530 = some suffix11544 := by decide +kernel

private theorem ok_root_9_0_1_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_0.r.l T5_1.l.r suffix11544 = some suffix11563 := by decide +kernel

private theorem ok_root_9_0_1_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_0.r.r T5_1.l.l suffix11563 = some suffix11563 := by decide +kernel

private theorem ok_root_9_0_1_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_0.r.r T5_1.l.r suffix11563 = some suffix11564 := by decide +kernel

private theorem ok_root_9_0_1_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_0.r.l T5_1.l.l suffix11564 = some suffix11565 := by decide +kernel

private theorem ok_root_9_0_1_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_0.r.l T5_1.l.r suffix11565 = some suffix11574 := by decide +kernel

private theorem ok_root_9_0_1_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_0.r.r T5_1.l.l suffix11574 = some suffix11574 := by decide +kernel

private theorem ok_root_9_0_1_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_0.r.r T5_1.l.r suffix11574 = some suffix11575 := by decide +kernel

private theorem ok_root_9_0_1_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_0.r.l T5_1.l.l suffix11575 = some suffix11598 := by decide +kernel

private theorem ok_root_9_0_1_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_0.r.l T5_1.l.r suffix11598 = some suffix11625 := by decide +kernel

private theorem ok_root_9_0_1_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_0.r.r T5_1.l.l suffix11625 = some suffix11626 := by decide +kernel

private theorem ok_root_9_0_1_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_0.r.r T5_1.l.r suffix11626 = some suffix11627 := by decide +kernel

private theorem ok_root_9_0_1_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_0.r.l T5_1.l.l suffix11627 = some suffix11649 := by decide +kernel

private theorem ok_root_9_0_1_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_0.r.l T5_1.l.r suffix11649 = some suffix11679 := by decide +kernel

private theorem ok_root_9_0_1_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_0.r.r T5_1.l.l suffix11679 = some suffix11680 := by decide +kernel

private theorem ok_root_9_0_1_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_0.r.r T5_1.l.r suffix11680 = some suffix11681 := by decide +kernel

private theorem ok_root_9_0_1_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_0.r.l T5_1.l.l suffix11681 = some suffix11700 := by decide +kernel

private theorem ok_root_9_0_1_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_0.r.l T5_1.l.r suffix11700 = some suffix11720 := by decide +kernel

private theorem ok_root_9_0_1_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_0.r.r T5_1.l.l suffix11720 = some suffix11721 := by decide +kernel

private theorem ok_root_9_0_1_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_0.r.r T5_1.l.r suffix11721 = some suffix11722 := by decide +kernel

private theorem ok_root_9_0_1_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_0.r.l T5_1.l.l suffix11722 = some suffix11723 := by decide +kernel

private theorem ok_root_9_0_1_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_0.r.l T5_1.l.r suffix11723 = some suffix11735 := by decide +kernel

private theorem ok_root_9_0_1_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_0.r.r T5_1.l.l suffix11735 = some suffix11735 := by decide +kernel

private theorem ok_root_9_0_1_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_0.r.r T5_1.l.r suffix11735 = some suffix11736 := by decide +kernel

private theorem ok_root_9_0_1_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_0.r.l T5_1.l.l suffix11736 = some suffix11769 := by decide +kernel

private theorem ok_root_9_0_1_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_0.r.l T5_1.l.r suffix11769 = some suffix11802 := by decide +kernel

private theorem ok_root_9_0_1_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_0.r.r T5_1.l.l suffix11802 = some suffix11803 := by decide +kernel

private theorem ok_root_9_0_1_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_0.r.r T5_1.l.r suffix11803 = some suffix11804 := by decide +kernel

private theorem ok_root_9_0_1_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_0.r.l T5_1.l.l suffix11804 = some suffix11835 := by decide +kernel

private theorem ok_root_9_0_1_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_0.r.l T5_1.l.r suffix11835 = some suffix11868 := by decide +kernel

private theorem ok_root_9_0_1_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_0.r.r T5_1.l.l suffix11868 = some suffix11869 := by decide +kernel

private theorem ok_root_9_0_1_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_0.r.r T5_1.l.r suffix11869 = some suffix11880 := by decide +kernel

private theorem ok_root_9_0_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.l T4_0.r T5_1.l suffix11529 = some suffix11880 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_9.l T4_0.r T5_1.l suffix11530 = some suffix11880
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11681)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11575)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11564)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11563)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11544)
            · exact ok_root_9_0_1_b26_b0
            · exact ok_root_9_0_1_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11563)
            · exact ok_root_9_0_1_b26_b2
            · exact ok_root_9_0_1_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11565)
            · exact ok_root_9_0_1_b26_b4
            · exact ok_root_9_0_1_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11574)
            · exact ok_root_9_0_1_b26_b6
            · exact ok_root_9_0_1_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11598)
            · exact ok_root_9_0_1_b26_b8
            · exact ok_root_9_0_1_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11626)
            · exact ok_root_9_0_1_b26_b10
            · exact ok_root_9_0_1_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11649)
            · exact ok_root_9_0_1_b26_b12
            · exact ok_root_9_0_1_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11680)
            · exact ok_root_9_0_1_b26_b14
            · exact ok_root_9_0_1_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11722)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11700)
            · exact ok_root_9_0_1_b26_b16
            · exact ok_root_9_0_1_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11721)
            · exact ok_root_9_0_1_b26_b18
            · exact ok_root_9_0_1_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11723)
            · exact ok_root_9_0_1_b26_b20
            · exact ok_root_9_0_1_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11735)
            · exact ok_root_9_0_1_b26_b22
            · exact ok_root_9_0_1_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11769)
            · exact ok_root_9_0_1_b26_b24
            · exact ok_root_9_0_1_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11803)
            · exact ok_root_9_0_1_b26_b26
            · exact ok_root_9_0_1_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11835)
            · exact ok_root_9_0_1_b26_b28
            · exact ok_root_9_0_1_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11869)
            · exact ok_root_9_0_1_b26_b30
            · exact ok_root_9_0_1_b26_b31

private theorem ok_root_9_0_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.l T4_0.r T5_1.r suffix11880 = some suffix11991 := by decide +kernel

private theorem ok_root_9_0_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.r T4_0.l T5_1.l suffix11991 = some suffix12060 := by decide +kernel

private theorem ok_root_9_0_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.r T4_0.l T5_1.r suffix12060 = some suffix12065 := by decide +kernel

private theorem ok_root_9_0_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.r T4_0.r T5_1.l suffix12065 = some suffix12138 := by decide +kernel

private theorem ok_root_9_0_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.r T4_0.r T5_1.r suffix12138 = some suffix12159 := by decide +kernel

private theorem ok_root_9_0_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_9.v).add T4_0.v).add T5_1.v) T1_8 T2_3 T3_9 T4_0 T5_1 suffix10372 = some suffix12159 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_3 T3_9 T4_0 T5_1 suffix10373 = some suffix12159
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10439)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10391)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10388)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10384)
            · exact ok_root_9_0_1_b0
            · exact ok_root_9_0_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10387)
            · exact ok_root_9_0_1_b2
            · exact ok_root_9_0_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10389)
            · exact ok_root_9_0_1_b4
            · exact ok_root_9_0_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10390)
            · exact ok_root_9_0_1_b6
            · exact ok_root_9_0_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10413)
            · exact ok_root_9_0_1_b8
            · exact ok_root_9_0_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10429)
            · exact ok_root_9_0_1_b10
            · exact ok_root_9_0_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10434)
            · exact ok_root_9_0_1_b12
            · exact ok_root_9_0_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10438)
            · exact ok_root_9_0_1_b14
            · exact ok_root_9_0_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10472)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10457)
            · exact ok_root_9_0_1_b16
            · exact ok_root_9_0_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10468)
            · exact ok_root_9_0_1_b18
            · exact ok_root_9_0_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10470)
            · exact ok_root_9_0_1_b20
            · exact ok_root_9_0_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10471)
            · exact ok_root_9_0_1_b22
            · exact ok_root_9_0_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11991)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11320)
            · exact ok_root_9_0_1_b24
            · exact ok_root_9_0_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11880)
            · exact ok_root_9_0_1_b26
            · exact ok_root_9_0_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12060)
            · exact ok_root_9_0_1_b28
            · exact ok_root_9_0_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12138)
            · exact ok_root_9_0_1_b30
            · exact ok_root_9_0_1_b31

private theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix12159 = some suffix12165 := by decide +kernel

private theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix12165 = some suffix12165 := by decide +kernel

private theorem ok_root_9_0_4 : run_root_9_0 T5_4 suffix12165 = some suffix12165 := by decide +kernel

private theorem ok_root_9_0_5 : run_root_9_0 T5_5 suffix12165 = some suffix12165 := by decide +kernel

private theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix12165 = some suffix12165 := by decide +kernel

private theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix12165 = some suffix12165 := by decide +kernel

private theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix12165 = some suffix12165 := by decide +kernel

private theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix12165 = some suffix12165 := by decide +kernel

private theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix12165 = some suffix12165 := by decide +kernel

private theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix12165 = some suffix12166 := by decide +kernel

private theorem ok_root_9_0 : run_root_9 T4_0 suffix9973 = some suffix12166 := by
  have h12 : allH [] run_root_9_0 suffix12166 = some suffix12166 := rfl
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

private theorem ok_root_9_1 : run_root_9 T4_1 suffix12166 = some suffix12179 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix12179 = some suffix12179 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix12179 = some suffix12179 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix12179 = some suffix12179 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix12179 = some suffix12179 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix12179 = some suffix12179 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix12179 = some suffix12179 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix12179 = some suffix12179 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix12179 = some suffix12179 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix12179 = some suffix12182 := by decide +kernel

private noncomputable def run_root_9_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_9.v).add T4_11.v).add v.v) T1_8 T2_3 T3_9 T4_11 v

private theorem ok_root_9_11_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.l T4_11.l T5_0.l suffix12183 = some suffix12184 := by decide +kernel

private theorem ok_root_9_11_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.l T4_11.l T5_0.r suffix12184 = some suffix12185 := by decide +kernel

private theorem ok_root_9_11_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.l T4_11.r T5_0.l suffix12185 = some suffix12186 := by decide +kernel

private theorem ok_root_9_11_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.l T4_11.r T5_0.r suffix12186 = some suffix12187 := by decide +kernel

private theorem ok_root_9_11_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.r T4_11.l T5_0.l suffix12187 = some suffix12187 := by decide +kernel

private theorem ok_root_9_11_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.r T4_11.l T5_0.r suffix12187 = some suffix12187 := by decide +kernel

private theorem ok_root_9_11_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.r T4_11.r T5_0.l suffix12187 = some suffix12187 := by decide +kernel

private theorem ok_root_9_11_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.r T4_11.r T5_0.r suffix12187 = some suffix12187 := by decide +kernel

private theorem ok_root_9_11_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.l T4_11.l T5_0.l suffix12187 = some suffix12188 := by decide +kernel

private theorem ok_root_9_11_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.l T4_11.l T5_0.r suffix12188 = some suffix12189 := by decide +kernel

private theorem ok_root_9_11_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.l T4_11.r T5_0.l suffix12189 = some suffix12190 := by decide +kernel

private theorem ok_root_9_11_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.l T4_11.r T5_0.r suffix12190 = some suffix12204 := by decide +kernel

private theorem ok_root_9_11_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.r T4_11.l T5_0.l suffix12204 = some suffix12204 := by decide +kernel

private theorem ok_root_9_11_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.r T4_11.l T5_0.r suffix12204 = some suffix12204 := by decide +kernel

private theorem ok_root_9_11_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.r T4_11.r T5_0.l suffix12204 = some suffix12204 := by decide +kernel

private theorem ok_root_9_11_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.r T4_11.r T5_0.r suffix12204 = some suffix12205 := by decide +kernel

private theorem ok_root_9_11_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_9.l T4_11.l T5_0.l suffix12205 = some suffix12206 := by decide +kernel

private theorem ok_root_9_11_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_3.l T3_9.l T4_11.l T5_0.r suffix12206 = some suffix12207 := by decide +kernel

private theorem ok_root_9_11_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_3.l T3_9.l T4_11.r T5_0.l suffix12207 = some suffix12208 := by decide +kernel

private theorem ok_root_9_11_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_3.l T3_9.l T4_11.r T5_0.r suffix12208 = some suffix12219 := by decide +kernel

private theorem ok_root_9_11_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_9.r T4_11.l T5_0.l suffix12219 = some suffix12219 := by decide +kernel

private theorem ok_root_9_11_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_3.l T3_9.r T4_11.l T5_0.r suffix12219 = some suffix12219 := by decide +kernel

private theorem ok_root_9_11_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_3.l T3_9.r T4_11.r T5_0.l suffix12219 = some suffix12219 := by decide +kernel

private theorem ok_root_9_11_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_3.l T3_9.r T4_11.r T5_0.r suffix12219 = some suffix12219 := by decide +kernel

private theorem ok_root_9_11_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_9.l T4_11.l T5_0.l suffix12219 = some suffix12220 := by decide +kernel

private theorem ok_root_9_11_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.l T4_11.l T5_0.r suffix12220 = some suffix12231 := by decide +kernel

private theorem ok_root_9_11_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_9.l T4_11.r T5_0.l suffix12231 = some suffix12245 := by decide +kernel

private theorem ok_root_9_11_0_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.l T5_0.r.l suffix12246 = some suffix12247 := by decide +kernel

private theorem ok_root_9_11_0_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.l T5_0.r.r suffix12247 = some suffix12248 := by decide +kernel

private theorem ok_root_9_11_0_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.r T5_0.r.l suffix12248 = some suffix12249 := by decide +kernel

private theorem ok_root_9_11_0_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.r T5_0.r.r suffix12249 = some suffix12250 := by decide +kernel

private theorem ok_root_9_11_0_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.l T5_0.r.l suffix12250 = some suffix12251 := by decide +kernel

private theorem ok_root_9_11_0_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.l T5_0.r.r suffix12251 = some suffix12252 := by decide +kernel

private theorem ok_root_9_11_0_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.r T5_0.r.l suffix12252 = some suffix12253 := by decide +kernel

private theorem ok_root_9_11_0_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.r T5_0.r.r suffix12253 = some suffix12254 := by decide +kernel

private theorem ok_root_9_11_0_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.l T5_0.r.l suffix12254 = some suffix12255 := by decide +kernel

private theorem ok_root_9_11_0_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.l T5_0.r.r suffix12255 = some suffix12256 := by decide +kernel

private theorem ok_root_9_11_0_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.r T5_0.r.l suffix12256 = some suffix12257 := by decide +kernel

private theorem ok_root_9_11_0_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.r T5_0.r.r suffix12257 = some suffix12290 := by decide +kernel

private theorem ok_root_9_11_0_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.l T5_0.r.l suffix12290 = some suffix12291 := by decide +kernel

private theorem ok_root_9_11_0_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.l T5_0.r.r suffix12291 = some suffix12292 := by decide +kernel

private theorem ok_root_9_11_0_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.r T5_0.r.l suffix12292 = some suffix12293 := by decide +kernel

private theorem ok_root_9_11_0_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.r T5_0.r.r suffix12293 = some suffix12294 := by decide +kernel

private theorem ok_root_9_11_0_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.l T5_0.r.l suffix12294 = some suffix12295 := by decide +kernel

private theorem ok_root_9_11_0_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.l T5_0.r.r suffix12295 = some suffix12296 := by decide +kernel

private theorem ok_root_9_11_0_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.r T5_0.r.l suffix12296 = some suffix12297 := by decide +kernel

private theorem ok_root_9_11_0_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.r T5_0.r.r suffix12297 = some suffix12330 := by decide +kernel

private theorem ok_root_9_11_0_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.l T5_0.r.l suffix12330 = some suffix12331 := by decide +kernel

private theorem ok_root_9_11_0_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.l T5_0.r.r suffix12331 = some suffix12332 := by decide +kernel

private theorem ok_root_9_11_0_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.r T5_0.r.l suffix12332 = some suffix12333 := by decide +kernel

private theorem ok_root_9_11_0_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.r T5_0.r.r suffix12333 = some suffix12334 := by decide +kernel

private theorem ok_root_9_11_0_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.l T5_0.r.l suffix12334 = some suffix12367 := by decide +kernel

private theorem ok_root_9_11_0_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.l T5_0.r.r suffix12367 = some suffix12400 := by decide +kernel

private theorem ok_root_9_11_0_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.r T5_0.r.l suffix12400 = some suffix12433 := by decide +kernel

private theorem ok_root_9_11_0_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.r T5_0.r.r suffix12433 = some suffix12466 := by decide +kernel

private theorem ok_root_9_11_0_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.l T5_0.r.l suffix12466 = some suffix12467 := by decide +kernel

private theorem ok_root_9_11_0_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.l T5_0.r.r suffix12467 = some suffix12468 := by decide +kernel

private theorem ok_root_9_11_0_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.r T5_0.r.l suffix12468 = some suffix12469 := by decide +kernel

private theorem ok_root_9_11_0_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.r T5_0.r.r suffix12469 = some suffix12502 := by decide +kernel

private theorem ok_root_9_11_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.l T4_11.r T5_0.r suffix12245 = some suffix12502 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_9.l T4_11.r T5_0.r suffix12246 = some suffix12502
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12294)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12254)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12247)
            · exact ok_root_9_11_0_b27_b0
            · exact ok_root_9_11_0_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12249)
            · exact ok_root_9_11_0_b27_b2
            · exact ok_root_9_11_0_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12251)
            · exact ok_root_9_11_0_b27_b4
            · exact ok_root_9_11_0_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12253)
            · exact ok_root_9_11_0_b27_b6
            · exact ok_root_9_11_0_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12290)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12255)
            · exact ok_root_9_11_0_b27_b8
            · exact ok_root_9_11_0_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12257)
            · exact ok_root_9_11_0_b27_b10
            · exact ok_root_9_11_0_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12291)
            · exact ok_root_9_11_0_b27_b12
            · exact ok_root_9_11_0_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12293)
            · exact ok_root_9_11_0_b27_b14
            · exact ok_root_9_11_0_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12334)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12295)
            · exact ok_root_9_11_0_b27_b16
            · exact ok_root_9_11_0_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12297)
            · exact ok_root_9_11_0_b27_b18
            · exact ok_root_9_11_0_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12331)
            · exact ok_root_9_11_0_b27_b20
            · exact ok_root_9_11_0_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12333)
            · exact ok_root_9_11_0_b27_b22
            · exact ok_root_9_11_0_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12367)
            · exact ok_root_9_11_0_b27_b24
            · exact ok_root_9_11_0_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
            · exact ok_root_9_11_0_b27_b26
            · exact ok_root_9_11_0_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12467)
            · exact ok_root_9_11_0_b27_b28
            · exact ok_root_9_11_0_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12469)
            · exact ok_root_9_11_0_b27_b30
            · exact ok_root_9_11_0_b27_b31

private theorem ok_root_9_11_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_9.r T4_11.l T5_0.l suffix12502 = some suffix12502 := by decide +kernel

private theorem ok_root_9_11_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.r T4_11.l T5_0.r suffix12502 = some suffix12502 := by decide +kernel

private theorem ok_root_9_11_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_9.r T4_11.r T5_0.l suffix12502 = some suffix12503 := by decide +kernel

private theorem ok_root_9_11_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.r T4_11.r T5_0.r suffix12503 = some suffix12508 := by decide +kernel

private theorem ok_root_9_11_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_9.v).add T4_11.v).add T5_0.v) T1_8 T2_3 T3_9 T4_11 T5_0 suffix12182 = some suffix12508 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_3 T3_9 T4_11 T5_0 suffix12183 = some suffix12508
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12205)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12184)
            · exact ok_root_9_11_0_b0
            · exact ok_root_9_11_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12186)
            · exact ok_root_9_11_0_b2
            · exact ok_root_9_11_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
            · exact ok_root_9_11_0_b4
            · exact ok_root_9_11_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
            · exact ok_root_9_11_0_b6
            · exact ok_root_9_11_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12188)
            · exact ok_root_9_11_0_b8
            · exact ok_root_9_11_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12190)
            · exact ok_root_9_11_0_b10
            · exact ok_root_9_11_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
            · exact ok_root_9_11_0_b12
            · exact ok_root_9_11_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
            · exact ok_root_9_11_0_b14
            · exact ok_root_9_11_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12206)
            · exact ok_root_9_11_0_b16
            · exact ok_root_9_11_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12208)
            · exact ok_root_9_11_0_b18
            · exact ok_root_9_11_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
            · exact ok_root_9_11_0_b20
            · exact ok_root_9_11_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
            · exact ok_root_9_11_0_b22
            · exact ok_root_9_11_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12220)
            · exact ok_root_9_11_0_b24
            · exact ok_root_9_11_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12245)
            · exact ok_root_9_11_0_b26
            · exact ok_root_9_11_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12502)
            · exact ok_root_9_11_0_b28
            · exact ok_root_9_11_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12503)
            · exact ok_root_9_11_0_b30
            · exact ok_root_9_11_0_b31

private theorem ok_root_9_11_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.l T4_11.l T5_1.l suffix12509 = some suffix12509 := by decide +kernel

private theorem ok_root_9_11_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.l T4_11.l T5_1.r suffix12509 = some suffix12509 := by decide +kernel

private theorem ok_root_9_11_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.l T4_11.r T5_1.l suffix12509 = some suffix12514 := by decide +kernel

private theorem ok_root_9_11_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.l T4_11.r T5_1.r suffix12514 = some suffix12514 := by decide +kernel

private theorem ok_root_9_11_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.r T4_11.l T5_1.l suffix12514 = some suffix12514 := by decide +kernel

private theorem ok_root_9_11_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.r T4_11.l T5_1.r suffix12514 = some suffix12514 := by decide +kernel

private theorem ok_root_9_11_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.r T4_11.r T5_1.l suffix12514 = some suffix12514 := by decide +kernel

private theorem ok_root_9_11_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.r T4_11.r T5_1.r suffix12514 = some suffix12514 := by decide +kernel

private theorem ok_root_9_11_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.l T4_11.l T5_1.l suffix12514 = some suffix12514 := by decide +kernel

private theorem ok_root_9_11_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.l T4_11.l T5_1.r suffix12514 = some suffix12514 := by decide +kernel

private theorem ok_root_9_11_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.l T4_11.r T5_1.l suffix12514 = some suffix12524 := by decide +kernel

private theorem ok_root_9_11_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.l T4_11.r T5_1.r suffix12524 = some suffix12525 := by decide +kernel

private theorem ok_root_9_11_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.r T4_11.l T5_1.l suffix12525 = some suffix12525 := by decide +kernel

private theorem ok_root_9_11_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.r T4_11.l T5_1.r suffix12525 = some suffix12525 := by decide +kernel

private theorem ok_root_9_11_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.r T4_11.r T5_1.l suffix12525 = some suffix12526 := by decide +kernel

private theorem ok_root_9_11_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.r T4_11.r T5_1.r suffix12526 = some suffix12526 := by decide +kernel

private theorem ok_root_9_11_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.l T4_11.l T5_1.l suffix12526 = some suffix12526 := by decide +kernel

private theorem ok_root_9_11_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.l T4_11.l T5_1.r suffix12526 = some suffix12526 := by decide +kernel

private theorem ok_root_9_11_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.l T4_11.r T5_1.l suffix12526 = some suffix12535 := by decide +kernel

private theorem ok_root_9_11_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.l T4_11.r T5_1.r suffix12535 = some suffix12536 := by decide +kernel

private theorem ok_root_9_11_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.r T4_11.l T5_1.l suffix12536 = some suffix12536 := by decide +kernel

private theorem ok_root_9_11_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.r T4_11.l T5_1.r suffix12536 = some suffix12536 := by decide +kernel

private theorem ok_root_9_11_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.r T4_11.r T5_1.l suffix12536 = some suffix12536 := by decide +kernel

private theorem ok_root_9_11_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.r T4_11.r T5_1.r suffix12536 = some suffix12536 := by decide +kernel

private theorem ok_root_9_11_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.l T4_11.l T5_1.l suffix12536 = some suffix12539 := by decide +kernel

private theorem ok_root_9_11_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.l T4_11.l T5_1.r suffix12539 = some suffix12539 := by decide +kernel

private theorem ok_root_9_11_1_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.l T5_1.l.l suffix12540 = some suffix12541 := by decide +kernel

private theorem ok_root_9_11_1_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.l T5_1.l.r suffix12541 = some suffix12542 := by decide +kernel

private theorem ok_root_9_11_1_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.r T5_1.l.l suffix12542 = some suffix12575 := by decide +kernel

private theorem ok_root_9_11_1_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.r T5_1.l.r suffix12575 = some suffix12595 := by decide +kernel

private theorem ok_root_9_11_1_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.l T5_1.l.l suffix12595 = some suffix12596 := by decide +kernel

private theorem ok_root_9_11_1_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.l T5_1.l.r suffix12596 = some suffix12596 := by decide +kernel

private theorem ok_root_9_11_1_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.r T5_1.l.l suffix12596 = some suffix12597 := by decide +kernel

private theorem ok_root_9_11_1_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.r T5_1.l.r suffix12597 = some suffix12598 := by decide +kernel

private theorem ok_root_9_11_1_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.l T5_1.l.l suffix12598 = some suffix12599 := by decide +kernel

private theorem ok_root_9_11_1_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.l T5_1.l.r suffix12599 = some suffix12600 := by decide +kernel

private theorem ok_root_9_11_1_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.r T5_1.l.l suffix12600 = some suffix12633 := by decide +kernel

private theorem ok_root_9_11_1_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.r T5_1.l.r suffix12633 = some suffix12656 := by decide +kernel

private theorem ok_root_9_11_1_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.l T5_1.l.l suffix12656 = some suffix12657 := by decide +kernel

private theorem ok_root_9_11_1_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.l T5_1.l.r suffix12657 = some suffix12657 := by decide +kernel

private theorem ok_root_9_11_1_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.r T5_1.l.l suffix12657 = some suffix12658 := by decide +kernel

private theorem ok_root_9_11_1_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.r T5_1.l.r suffix12658 = some suffix12659 := by decide +kernel

private theorem ok_root_9_11_1_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.l T5_1.l.l suffix12659 = some suffix12660 := by decide +kernel

private theorem ok_root_9_11_1_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.l T5_1.l.r suffix12660 = some suffix12661 := by decide +kernel

private theorem ok_root_9_11_1_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.r T5_1.l.l suffix12661 = some suffix12694 := by decide +kernel

private theorem ok_root_9_11_1_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.r T5_1.l.r suffix12694 = some suffix12717 := by decide +kernel

private theorem ok_root_9_11_1_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.l T5_1.l.l suffix12717 = some suffix12718 := by decide +kernel

private theorem ok_root_9_11_1_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.l T5_1.l.r suffix12718 = some suffix12718 := by decide +kernel

private theorem ok_root_9_11_1_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.r T5_1.l.l suffix12718 = some suffix12719 := by decide +kernel

private theorem ok_root_9_11_1_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.r T5_1.l.r suffix12719 = some suffix12720 := by decide +kernel

private theorem ok_root_9_11_1_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.l T5_1.l.l suffix12720 = some suffix12721 := by decide +kernel

private theorem ok_root_9_11_1_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.l T5_1.l.r suffix12721 = some suffix12722 := by decide +kernel

private theorem ok_root_9_11_1_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.r T5_1.l.l suffix12722 = some suffix12755 := by decide +kernel

private theorem ok_root_9_11_1_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.r T5_1.l.r suffix12755 = some suffix12788 := by decide +kernel

private theorem ok_root_9_11_1_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.l T5_1.l.l suffix12788 = some suffix12789 := by decide +kernel

private theorem ok_root_9_11_1_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.l T5_1.l.r suffix12789 = some suffix12789 := by decide +kernel

private theorem ok_root_9_11_1_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.r T5_1.l.l suffix12789 = some suffix12820 := by decide +kernel

private theorem ok_root_9_11_1_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.r T5_1.l.r suffix12820 = some suffix12821 := by decide +kernel

private theorem ok_root_9_11_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.l T4_11.r T5_1.l suffix12539 = some suffix12821 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_9.l T4_11.r T5_1.l suffix12540 = some suffix12821
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12659)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12598)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12595)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12541)
            · exact ok_root_9_11_1_b26_b0
            · exact ok_root_9_11_1_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12575)
            · exact ok_root_9_11_1_b26_b2
            · exact ok_root_9_11_1_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
            · exact ok_root_9_11_1_b26_b4
            · exact ok_root_9_11_1_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12597)
            · exact ok_root_9_11_1_b26_b6
            · exact ok_root_9_11_1_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12656)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12599)
            · exact ok_root_9_11_1_b26_b8
            · exact ok_root_9_11_1_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12633)
            · exact ok_root_9_11_1_b26_b10
            · exact ok_root_9_11_1_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12657)
            · exact ok_root_9_11_1_b26_b12
            · exact ok_root_9_11_1_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12658)
            · exact ok_root_9_11_1_b26_b14
            · exact ok_root_9_11_1_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12720)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12660)
            · exact ok_root_9_11_1_b26_b16
            · exact ok_root_9_11_1_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12694)
            · exact ok_root_9_11_1_b26_b18
            · exact ok_root_9_11_1_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12718)
            · exact ok_root_9_11_1_b26_b20
            · exact ok_root_9_11_1_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
            · exact ok_root_9_11_1_b26_b22
            · exact ok_root_9_11_1_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12788)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12721)
            · exact ok_root_9_11_1_b26_b24
            · exact ok_root_9_11_1_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12755)
            · exact ok_root_9_11_1_b26_b26
            · exact ok_root_9_11_1_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12789)
            · exact ok_root_9_11_1_b26_b28
            · exact ok_root_9_11_1_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12820)
            · exact ok_root_9_11_1_b26_b30
            · exact ok_root_9_11_1_b26_b31

private theorem ok_root_9_11_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.l T4_11.r T5_1.r suffix12821 = some suffix12827 := by decide +kernel

private theorem ok_root_9_11_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.r T4_11.l T5_1.l suffix12827 = some suffix12827 := by decide +kernel

private theorem ok_root_9_11_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.r T4_11.l T5_1.r suffix12827 = some suffix12827 := by decide +kernel

private theorem ok_root_9_11_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.r T4_11.r T5_1.l suffix12827 = some suffix12831 := by decide +kernel

private theorem ok_root_9_11_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.r T4_11.r T5_1.r suffix12831 = some suffix12831 := by decide +kernel

private theorem ok_root_9_11_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_9.v).add T4_11.v).add T5_1.v) T1_8 T2_3 T3_9 T4_11 T5_1 suffix12508 = some suffix12831 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_3 T3_9 T4_11 T5_1 suffix12509 = some suffix12831
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12526)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12509)
            · exact ok_root_9_11_1_b0
            · exact ok_root_9_11_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
            · exact ok_root_9_11_1_b2
            · exact ok_root_9_11_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
            · exact ok_root_9_11_1_b4
            · exact ok_root_9_11_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
            · exact ok_root_9_11_1_b6
            · exact ok_root_9_11_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12525)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
            · exact ok_root_9_11_1_b8
            · exact ok_root_9_11_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12524)
            · exact ok_root_9_11_1_b10
            · exact ok_root_9_11_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12525)
            · exact ok_root_9_11_1_b12
            · exact ok_root_9_11_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12526)
            · exact ok_root_9_11_1_b14
            · exact ok_root_9_11_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12536)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12536)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12526)
            · exact ok_root_9_11_1_b16
            · exact ok_root_9_11_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12535)
            · exact ok_root_9_11_1_b18
            · exact ok_root_9_11_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12536)
            · exact ok_root_9_11_1_b20
            · exact ok_root_9_11_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12536)
            · exact ok_root_9_11_1_b22
            · exact ok_root_9_11_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12827)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12539)
            · exact ok_root_9_11_1_b24
            · exact ok_root_9_11_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12821)
            · exact ok_root_9_11_1_b26
            · exact ok_root_9_11_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12827)
            · exact ok_root_9_11_1_b28
            · exact ok_root_9_11_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12831)
            · exact ok_root_9_11_1_b30
            · exact ok_root_9_11_1_b31

private theorem ok_root_9_11_2 : run_root_9_11 T5_2 suffix12831 = some suffix12832 := by decide +kernel

private theorem ok_root_9_11_3 : run_root_9_11 T5_3 suffix12832 = some suffix12832 := by decide +kernel

private theorem ok_root_9_11_4 : run_root_9_11 T5_4 suffix12832 = some suffix12832 := by decide +kernel

private theorem ok_root_9_11_5 : run_root_9_11 T5_5 suffix12832 = some suffix12832 := by decide +kernel

private theorem ok_root_9_11_6 : run_root_9_11 T5_6 suffix12832 = some suffix12832 := by decide +kernel

private theorem ok_root_9_11_7 : run_root_9_11 T5_7 suffix12832 = some suffix12832 := by decide +kernel

private theorem ok_root_9_11_8 : run_root_9_11 T5_8 suffix12832 = some suffix12832 := by decide +kernel

private theorem ok_root_9_11_9 : run_root_9_11 T5_9 suffix12832 = some suffix12832 := by decide +kernel

private theorem ok_root_9_11_10 : run_root_9_11 T5_10 suffix12832 = some suffix12832 := by decide +kernel

private theorem ok_root_9_11_11 : run_root_9_11 T5_11 suffix12832 = some suffix12835 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix12182 = some suffix12835 := by
  have h12 : allH [] run_root_9_11 suffix12835 = some suffix12835 := rfl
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

private theorem ok_root_9 : run_root T3_9 suffix9973 = some suffix12835 := by
  have h12 : allH [] run_root_9 suffix12835 = some suffix12835 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix12835 = some suffix12847 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12847 = some suffix12849 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_3.v) T1_8 T2_3 L3 L4 L5 suffix0 = some suffix12849 := by
  have h12 : allH [] run_root suffix12849 = some suffix12849 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_3 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_03

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_8_3 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_3 L3 L4 L5 hs_8_3 = true := by
  rw [Replay08_03.original]
  exact Replay08_03.checked
#print axioms sub2_8_3
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_8_3 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
