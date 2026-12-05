import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell03_07
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_7.v).add v.v) T1_3 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix5 = some suffix55 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_7.v).add T3_2.v).add v.v) T1_3 T2_7 T3_2 v L5

private noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_7.v).add T3_2.v).add T4_0.v).add v.v) T1_3 T2_7 T3_2 T4_0 v

private theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix55 = some suffix58 := by decide +kernel

private theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix58 = some suffix59 := by decide +kernel

private theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix59 = some suffix60 := by decide +kernel

private theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix60 = some suffix61 := by decide +kernel

private theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix61 = some suffix61 := by decide +kernel

private theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix61 = some suffix61 := by decide +kernel

private theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix61 = some suffix61 := by decide +kernel

private theorem ok_root_2_0_7 : run_root_2_0 T5_7 suffix61 = some suffix61 := by decide +kernel

private theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix61 = some suffix61 := by decide +kernel

private theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix61 = some suffix62 := by decide +kernel

private theorem ok_root_2_0_10 : run_root_2_0 T5_10 suffix62 = some suffix270 := by decide +kernel

private theorem ok_root_2_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.l T4_0.l T5_11.l suffix271 = some suffix274 := by decide +kernel

private theorem ok_root_2_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.l T4_0.l T5_11.r suffix274 = some suffix275 := by decide +kernel

private theorem ok_root_2_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.l T4_0.r T5_11.l suffix275 = some suffix275 := by decide +kernel

private theorem ok_root_2_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.l T4_0.r T5_11.r suffix275 = some suffix275 := by decide +kernel

private theorem ok_root_2_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.r T4_0.l T5_11.l suffix275 = some suffix285 := by decide +kernel

private theorem ok_root_2_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.r T4_0.l T5_11.r suffix285 = some suffix286 := by decide +kernel

private theorem ok_root_2_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.r T4_0.r T5_11.l suffix286 = some suffix287 := by decide +kernel

private theorem ok_root_2_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.r T4_0.r T5_11.r suffix287 = some suffix288 := by decide +kernel

private theorem ok_root_2_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.l T4_0.l T5_11.l suffix288 = some suffix299 := by decide +kernel

private theorem ok_root_2_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.l T4_0.l T5_11.r suffix299 = some suffix300 := by decide +kernel

private theorem ok_root_2_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.l T4_0.r T5_11.l suffix300 = some suffix301 := by decide +kernel

private theorem ok_root_2_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.l T4_0.r T5_11.r suffix301 = some suffix301 := by decide +kernel

private theorem ok_root_2_0_11_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.l suffix302 = some suffix334 := by decide +kernel

private theorem ok_root_2_0_11_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.r suffix334 = some suffix335 := by decide +kernel

private theorem ok_root_2_0_11_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.l suffix335 = some suffix336 := by decide +kernel

private theorem ok_root_2_0_11_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.r suffix336 = some suffix337 := by decide +kernel

private theorem ok_root_2_0_11_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.l suffix337 = some suffix370 := by decide +kernel

private theorem ok_root_2_0_11_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.r suffix370 = some suffix402 := by decide +kernel

private theorem ok_root_2_0_11_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.l suffix402 = some suffix431 := by decide +kernel

private theorem ok_root_2_0_11_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.r suffix431 = some suffix456 := by decide +kernel

private theorem ok_root_2_0_11_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.l suffix456 = some suffix489 := by decide +kernel

private theorem ok_root_2_0_11_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.r suffix489 = some suffix490 := by decide +kernel

private theorem ok_root_2_0_11_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.l suffix490 = some suffix491 := by decide +kernel

private theorem ok_root_2_0_11_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.r suffix491 = some suffix492 := by decide +kernel

private theorem ok_root_2_0_11_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.l suffix492 = some suffix525 := by decide +kernel

private theorem ok_root_2_0_11_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.r suffix525 = some suffix558 := by decide +kernel

private theorem ok_root_2_0_11_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.l suffix558 = some suffix591 := by decide +kernel

private theorem ok_root_2_0_11_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.r suffix591 = some suffix624 := by decide +kernel

private theorem ok_root_2_0_11_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.l suffix624 = some suffix625 := by decide +kernel

private theorem ok_root_2_0_11_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.r suffix625 = some suffix626 := by decide +kernel

private theorem ok_root_2_0_11_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.l suffix626 = some suffix627 := by decide +kernel

private theorem ok_root_2_0_11_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.r suffix627 = some suffix628 := by decide +kernel

private theorem ok_root_2_0_11_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.l suffix628 = some suffix629 := by decide +kernel

private theorem ok_root_2_0_11_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.r suffix629 = some suffix630 := by decide +kernel

private theorem ok_root_2_0_11_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.l suffix630 = some suffix631 := by decide +kernel

private theorem ok_root_2_0_11_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.r suffix631 = some suffix632 := by decide +kernel

private theorem ok_root_2_0_11_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.l suffix632 = some suffix633 := by decide +kernel

private theorem ok_root_2_0_11_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.r suffix633 = some suffix634 := by decide +kernel

private theorem ok_root_2_0_11_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.l suffix634 = some suffix635 := by decide +kernel

private theorem ok_root_2_0_11_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.r suffix635 = some suffix636 := by decide +kernel

private theorem ok_root_2_0_11_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.l suffix636 = some suffix637 := by decide +kernel

private theorem ok_root_2_0_11_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.r suffix637 = some suffix638 := by decide +kernel

private theorem ok_root_2_0_11_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.l suffix638 = some suffix639 := by decide +kernel

private theorem ok_root_2_0_11_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.r suffix639 = some suffix640 := by decide +kernel

private theorem ok_root_2_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.r T4_0.l T5_11.l suffix301 = some suffix640 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_7.r T3_2.r T4_0.l T5_11.l suffix302 = some suffix640
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix624)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix456)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix337)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix334)
            · exact ok_root_2_0_11_b12_b0
            · exact ok_root_2_0_11_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_2_0_11_b12_b2
            · exact ok_root_2_0_11_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix370)
            · exact ok_root_2_0_11_b12_b4
            · exact ok_root_2_0_11_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix431)
            · exact ok_root_2_0_11_b12_b6
            · exact ok_root_2_0_11_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix492)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix489)
            · exact ok_root_2_0_11_b12_b8
            · exact ok_root_2_0_11_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix491)
            · exact ok_root_2_0_11_b12_b10
            · exact ok_root_2_0_11_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix525)
            · exact ok_root_2_0_11_b12_b12
            · exact ok_root_2_0_11_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_0_11_b12_b14
            · exact ok_root_2_0_11_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
            · exact ok_root_2_0_11_b12_b16
            · exact ok_root_2_0_11_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_2_0_11_b12_b18
            · exact ok_root_2_0_11_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
            · exact ok_root_2_0_11_b12_b20
            · exact ok_root_2_0_11_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
            · exact ok_root_2_0_11_b12_b22
            · exact ok_root_2_0_11_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix633)
            · exact ok_root_2_0_11_b12_b24
            · exact ok_root_2_0_11_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
            · exact ok_root_2_0_11_b12_b26
            · exact ok_root_2_0_11_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix637)
            · exact ok_root_2_0_11_b12_b28
            · exact ok_root_2_0_11_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
            · exact ok_root_2_0_11_b12_b30
            · exact ok_root_2_0_11_b12_b31

private theorem ok_root_2_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.r T4_0.l T5_11.r suffix640 = some suffix655 := by decide +kernel

private theorem ok_root_2_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.r T4_0.r T5_11.l suffix655 = some suffix665 := by decide +kernel

private theorem ok_root_2_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.r T4_0.r T5_11.r suffix665 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.l T4_0.l T5_11.l suffix666 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.l T4_0.l T5_11.r suffix666 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.l T4_0.r T5_11.l suffix666 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.l T4_0.r T5_11.r suffix666 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.r T4_0.l T5_11.l suffix666 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.r T4_0.l T5_11.r suffix666 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.r T4_0.r T5_11.l suffix666 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.r T4_0.r T5_11.r suffix666 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.l T4_0.l T5_11.l suffix666 = some suffix667 := by decide +kernel

private theorem ok_root_2_0_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.l T4_0.l T5_11.r suffix667 = some suffix667 := by decide +kernel

private theorem ok_root_2_0_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.l T4_0.r T5_11.l suffix667 = some suffix667 := by decide +kernel

private theorem ok_root_2_0_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.l T4_0.r T5_11.r suffix667 = some suffix667 := by decide +kernel

private theorem ok_root_2_0_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.r T4_0.l T5_11.l suffix667 = some suffix668 := by decide +kernel

private theorem ok_root_2_0_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.r T4_0.l T5_11.r suffix668 = some suffix669 := by decide +kernel

private theorem ok_root_2_0_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.r T4_0.r T5_11.l suffix669 = some suffix669 := by decide +kernel

private theorem ok_root_2_0_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.r T4_0.r T5_11.r suffix669 = some suffix669 := by decide +kernel

private theorem ok_root_2_0_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_7.v).add T3_2.v).add T4_0.v).add T5_11.v) T1_3 T2_7 T3_2 T4_0 T5_11 suffix270 = some suffix669 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_7 T3_2 T4_0 T5_11 suffix271 = some suffix669
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix288)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix274)
            · exact ok_root_2_0_11_b0
            · exact ok_root_2_0_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix275)
            · exact ok_root_2_0_11_b2
            · exact ok_root_2_0_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
            · exact ok_root_2_0_11_b4
            · exact ok_root_2_0_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix287)
            · exact ok_root_2_0_11_b6
            · exact ok_root_2_0_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix299)
            · exact ok_root_2_0_11_b8
            · exact ok_root_2_0_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix301)
            · exact ok_root_2_0_11_b10
            · exact ok_root_2_0_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_2_0_11_b12
            · exact ok_root_2_0_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
            · exact ok_root_2_0_11_b14
            · exact ok_root_2_0_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_0_11_b16
            · exact ok_root_2_0_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_0_11_b18
            · exact ok_root_2_0_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_0_11_b20
            · exact ok_root_2_0_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_0_11_b22
            · exact ok_root_2_0_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_2_0_11_b24
            · exact ok_root_2_0_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_2_0_11_b26
            · exact ok_root_2_0_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
            · exact ok_root_2_0_11_b28
            · exact ok_root_2_0_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_2_0_11_b30
            · exact ok_root_2_0_11_b31

private theorem ok_root_2_0 : run_root_2 T4_0 suffix55 = some suffix669 := by
  have h12 : allH [] run_root_2_0 suffix669 = some suffix669 := rfl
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

private theorem ok_root_2_1 : run_root_2 T4_1 suffix669 = some suffix671 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix671 = some suffix671 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix671 = some suffix671 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix671 = some suffix671 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix671 = some suffix671 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix671 = some suffix671 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix671 = some suffix671 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix671 = some suffix671 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix671 = some suffix671 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix671 = some suffix708 := by decide +kernel

private noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_7.v).add T3_2.v).add T4_11.v).add v.v) T1_3 T2_7 T3_2 T4_11 v

private theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix708 = some suffix709 := by decide +kernel

private theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix709 = some suffix709 := by decide +kernel

private theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix709 = some suffix709 := by decide +kernel

private theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix709 = some suffix709 := by decide +kernel

private theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix709 = some suffix709 := by decide +kernel

private theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix709 = some suffix709 := by decide +kernel

private theorem ok_root_2_11_6 : run_root_2_11 T5_6 suffix709 = some suffix709 := by decide +kernel

private theorem ok_root_2_11_7 : run_root_2_11 T5_7 suffix709 = some suffix709 := by decide +kernel

private theorem ok_root_2_11_8 : run_root_2_11 T5_8 suffix709 = some suffix709 := by decide +kernel

private theorem ok_root_2_11_9 : run_root_2_11 T5_9 suffix709 = some suffix716 := by decide +kernel

private theorem ok_root_2_11_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_7.l T3_2.l T4_11.l T5_10.l suffix717 = some suffix730 := by decide +kernel

private theorem ok_root_2_11_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_7.l T3_2.l T4_11.l T5_10.r suffix730 = some suffix800 := by decide +kernel

private theorem ok_root_2_11_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_7.l T3_2.l T4_11.r T5_10.l suffix800 = some suffix804 := by decide +kernel

private theorem ok_root_2_11_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_7.l T3_2.l T4_11.r T5_10.r suffix804 = some suffix845 := by decide +kernel

private theorem ok_root_2_11_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_7.l T3_2.r T4_11.l T5_10.l suffix845 = some suffix846 := by decide +kernel

private theorem ok_root_2_11_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_7.l T3_2.r T4_11.l T5_10.r suffix846 = some suffix857 := by decide +kernel

private theorem ok_root_2_11_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_7.l T3_2.r T4_11.r T5_10.l suffix857 = some suffix858 := by decide +kernel

private theorem ok_root_2_11_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_7.l T3_2.r T4_11.r T5_10.r suffix858 = some suffix902 := by decide +kernel

private theorem ok_root_2_11_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_7.r T3_2.l T4_11.l T5_10.l suffix902 = some suffix1024 := by decide +kernel

private theorem ok_root_2_11_10_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.l suffix1025 = some suffix1026 := by decide +kernel

private theorem ok_root_2_11_10_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.r suffix1026 = some suffix1027 := by decide +kernel

private theorem ok_root_2_11_10_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.l suffix1027 = some suffix1052 := by decide +kernel

private theorem ok_root_2_11_10_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.r suffix1052 = some suffix1068 := by decide +kernel

private theorem ok_root_2_11_10_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.l suffix1068 = some suffix1093 := by decide +kernel

private theorem ok_root_2_11_10_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.r suffix1093 = some suffix1104 := by decide +kernel

private theorem ok_root_2_11_10_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.l suffix1104 = some suffix1137 := by decide +kernel

private theorem ok_root_2_11_10_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.r suffix1137 = some suffix1170 := by decide +kernel

private theorem ok_root_2_11_10_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.l suffix1170 = some suffix1171 := by decide +kernel

private theorem ok_root_2_11_10_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.r suffix1171 = some suffix1172 := by decide +kernel

private theorem ok_root_2_11_10_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.l suffix1172 = some suffix1187 := by decide +kernel

private theorem ok_root_2_11_10_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.r suffix1187 = some suffix1194 := by decide +kernel

private theorem ok_root_2_11_10_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.l suffix1194 = some suffix1216 := by decide +kernel

private theorem ok_root_2_11_10_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.r suffix1216 = some suffix1225 := by decide +kernel

private theorem ok_root_2_11_10_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.l suffix1225 = some suffix1258 := by decide +kernel

private theorem ok_root_2_11_10_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.r suffix1258 = some suffix1290 := by decide +kernel

private theorem ok_root_2_11_10_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.l suffix1290 = some suffix1291 := by decide +kernel

private theorem ok_root_2_11_10_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.l.l T5_10.r.r suffix1291 = some suffix1291 := by decide +kernel

private theorem ok_root_2_11_10_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.l suffix1291 = some suffix1292 := by decide +kernel

private theorem ok_root_2_11_10_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.l.r T5_10.r.r suffix1292 = some suffix1293 := by decide +kernel

private theorem ok_root_2_11_10_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.l suffix1293 = some suffix1294 := by decide +kernel

private theorem ok_root_2_11_10_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.l.l T5_10.r.r suffix1294 = some suffix1295 := by decide +kernel

private theorem ok_root_2_11_10_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.l suffix1295 = some suffix1296 := by decide +kernel

private theorem ok_root_2_11_10_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.l.r T5_10.r.r suffix1296 = some suffix1297 := by decide +kernel

private theorem ok_root_2_11_10_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.l suffix1297 = some suffix1298 := by decide +kernel

private theorem ok_root_2_11_10_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.l.l T5_10.r.r suffix1298 = some suffix1298 := by decide +kernel

private theorem ok_root_2_11_10_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.l suffix1298 = some suffix1299 := by decide +kernel

private theorem ok_root_2_11_10_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.l.r T5_10.r.r suffix1299 = some suffix1300 := by decide +kernel

private theorem ok_root_2_11_10_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.l suffix1300 = some suffix1301 := by decide +kernel

private theorem ok_root_2_11_10_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.l.l T5_10.r.r suffix1301 = some suffix1302 := by decide +kernel

private theorem ok_root_2_11_10_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.l suffix1302 = some suffix1322 := by decide +kernel

private theorem ok_root_2_11_10_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.l.r T5_10.r.r suffix1322 = some suffix1333 := by decide +kernel

private theorem ok_root_2_11_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_7.r T3_2.l T4_11.l T5_10.r suffix1024 = some suffix1333 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_7.r T3_2.l T4_11.l T5_10.r suffix1025 = some suffix1333
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1290)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1026)
            · exact ok_root_2_11_10_b9_b0
            · exact ok_root_2_11_10_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
            · exact ok_root_2_11_10_b9_b2
            · exact ok_root_2_11_10_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
            · exact ok_root_2_11_10_b9_b4
            · exact ok_root_2_11_10_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
            · exact ok_root_2_11_10_b9_b6
            · exact ok_root_2_11_10_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
            · exact ok_root_2_11_10_b9_b8
            · exact ok_root_2_11_10_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1187)
            · exact ok_root_2_11_10_b9_b10
            · exact ok_root_2_11_10_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1216)
            · exact ok_root_2_11_10_b9_b12
            · exact ok_root_2_11_10_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1258)
            · exact ok_root_2_11_10_b9_b14
            · exact ok_root_2_11_10_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1293)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_2_11_10_b9_b16
            · exact ok_root_2_11_10_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1292)
            · exact ok_root_2_11_10_b9_b18
            · exact ok_root_2_11_10_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1294)
            · exact ok_root_2_11_10_b9_b20
            · exact ok_root_2_11_10_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1296)
            · exact ok_root_2_11_10_b9_b22
            · exact ok_root_2_11_10_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1300)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
            · exact ok_root_2_11_10_b9_b24
            · exact ok_root_2_11_10_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1299)
            · exact ok_root_2_11_10_b9_b26
            · exact ok_root_2_11_10_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1301)
            · exact ok_root_2_11_10_b9_b28
            · exact ok_root_2_11_10_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
            · exact ok_root_2_11_10_b9_b30
            · exact ok_root_2_11_10_b9_b31

private theorem ok_root_2_11_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_7.r T3_2.l T4_11.r T5_10.l suffix1333 = some suffix1355 := by decide +kernel

private theorem ok_root_2_11_10_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.l suffix1356 = some suffix1372 := by decide +kernel

private theorem ok_root_2_11_10_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.r suffix1372 = some suffix1389 := by decide +kernel

private theorem ok_root_2_11_10_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.l suffix1389 = some suffix1390 := by decide +kernel

private theorem ok_root_2_11_10_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.r suffix1390 = some suffix1391 := by decide +kernel

private theorem ok_root_2_11_10_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.r.l T5_10.r.l suffix1391 = some suffix1424 := by decide +kernel

private theorem ok_root_2_11_10_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.r.l T5_10.r.r suffix1424 = some suffix1457 := by decide +kernel

private theorem ok_root_2_11_10_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.r.r T5_10.r.l suffix1457 = some suffix1480 := by decide +kernel

private theorem ok_root_2_11_10_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.l.r T4_11.r.r T5_10.r.r suffix1480 = some suffix1511 := by decide +kernel

private theorem ok_root_2_11_10_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.r.l T5_10.r.l suffix1511 = some suffix1521 := by decide +kernel

private theorem ok_root_2_11_10_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.r.l T5_10.r.r suffix1521 = some suffix1522 := by decide +kernel

private theorem ok_root_2_11_10_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.r.r T5_10.r.l suffix1522 = some suffix1523 := by decide +kernel

private theorem ok_root_2_11_10_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.l T4_11.r.r T5_10.r.r suffix1523 = some suffix1524 := by decide +kernel

private theorem ok_root_2_11_10_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.r.l T5_10.r.l suffix1524 = some suffix1556 := by decide +kernel

private theorem ok_root_2_11_10_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.r.l T5_10.r.r suffix1556 = some suffix1589 := by decide +kernel

private theorem ok_root_2_11_10_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.r.r T5_10.r.l suffix1589 = some suffix1607 := by decide +kernel

private theorem ok_root_2_11_10_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.l.r T4_11.r.r T5_10.r.r suffix1607 = some suffix1640 := by decide +kernel

private theorem ok_root_2_11_10_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.l suffix1640 = some suffix1641 := by decide +kernel

private theorem ok_root_2_11_10_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.r.l T5_10.r.r suffix1641 = some suffix1642 := by decide +kernel

private theorem ok_root_2_11_10_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.l suffix1642 = some suffix1642 := by decide +kernel

private theorem ok_root_2_11_10_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.l T4_11.r.r T5_10.r.r suffix1642 = some suffix1642 := by decide +kernel

private theorem ok_root_2_11_10_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.r.l T5_10.r.l suffix1642 = some suffix1643 := by decide +kernel

private theorem ok_root_2_11_10_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.r.l T5_10.r.r suffix1643 = some suffix1644 := by decide +kernel

private theorem ok_root_2_11_10_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.r.r T5_10.r.l suffix1644 = some suffix1645 := by decide +kernel

private theorem ok_root_2_11_10_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.l.r T4_11.r.r T5_10.r.r suffix1645 = some suffix1646 := by decide +kernel

private theorem ok_root_2_11_10_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.r.l T5_10.r.l suffix1646 = some suffix1647 := by decide +kernel

private theorem ok_root_2_11_10_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.r.l T5_10.r.r suffix1647 = some suffix1648 := by decide +kernel

private theorem ok_root_2_11_10_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.r.r T5_10.r.l suffix1648 = some suffix1648 := by decide +kernel

private theorem ok_root_2_11_10_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.l T4_11.r.r T5_10.r.r suffix1648 = some suffix1649 := by decide +kernel

private theorem ok_root_2_11_10_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.r.l T5_10.r.l suffix1649 = some suffix1650 := by decide +kernel

private theorem ok_root_2_11_10_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.r.l T5_10.r.r suffix1650 = some suffix1671 := by decide +kernel

private theorem ok_root_2_11_10_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.r.r T5_10.r.l suffix1671 = some suffix1672 := by decide +kernel

private theorem ok_root_2_11_10_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.l.r T4_11.r.r T5_10.r.r suffix1672 = some suffix1673 := by decide +kernel

private theorem ok_root_2_11_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_7.r T3_2.l T4_11.r T5_10.r suffix1355 = some suffix1673 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_7.r T3_2.l T4_11.r T5_10.r suffix1356 = some suffix1673
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1640)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1511)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
            · exact ok_root_2_11_10_b11_b0
            · exact ok_root_2_11_10_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
            · exact ok_root_2_11_10_b11_b2
            · exact ok_root_2_11_10_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_2_11_10_b11_b4
            · exact ok_root_2_11_10_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1480)
            · exact ok_root_2_11_10_b11_b6
            · exact ok_root_2_11_10_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1524)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1521)
            · exact ok_root_2_11_10_b11_b8
            · exact ok_root_2_11_10_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1523)
            · exact ok_root_2_11_10_b11_b10
            · exact ok_root_2_11_10_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1556)
            · exact ok_root_2_11_10_b11_b12
            · exact ok_root_2_11_10_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1607)
            · exact ok_root_2_11_10_b11_b14
            · exact ok_root_2_11_10_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1646)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1641)
            · exact ok_root_2_11_10_b11_b16
            · exact ok_root_2_11_10_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1642)
            · exact ok_root_2_11_10_b11_b18
            · exact ok_root_2_11_10_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1643)
            · exact ok_root_2_11_10_b11_b20
            · exact ok_root_2_11_10_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1645)
            · exact ok_root_2_11_10_b11_b22
            · exact ok_root_2_11_10_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1647)
            · exact ok_root_2_11_10_b11_b24
            · exact ok_root_2_11_10_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1648)
            · exact ok_root_2_11_10_b11_b26
            · exact ok_root_2_11_10_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1650)
            · exact ok_root_2_11_10_b11_b28
            · exact ok_root_2_11_10_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
            · exact ok_root_2_11_10_b11_b30
            · exact ok_root_2_11_10_b11_b31

private theorem ok_root_2_11_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_7.r T3_2.r T4_11.l T5_10.l suffix1673 = some suffix1791 := by decide +kernel

private theorem ok_root_2_11_10_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_11.l.l T5_10.r.l suffix1792 = some suffix1809 := by decide +kernel

private theorem ok_root_2_11_10_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_11.l.l T5_10.r.r suffix1809 = some suffix1815 := by decide +kernel

private theorem ok_root_2_11_10_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_11.l.r T5_10.r.l suffix1815 = some suffix1848 := by decide +kernel

private theorem ok_root_2_11_10_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_11.l.r T5_10.r.r suffix1848 = some suffix1880 := by decide +kernel

private theorem ok_root_2_11_10_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_11.l.l T5_10.r.l suffix1880 = some suffix1881 := by decide +kernel

private theorem ok_root_2_11_10_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_11.l.l T5_10.r.r suffix1881 = some suffix1882 := by decide +kernel

private theorem ok_root_2_11_10_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_11.l.r T5_10.r.l suffix1882 = some suffix1905 := by decide +kernel

private theorem ok_root_2_11_10_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_11.l.r T5_10.r.r suffix1905 = some suffix1906 := by decide +kernel

private theorem ok_root_2_11_10_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_11.l.l T5_10.r.l suffix1906 = some suffix1926 := by decide +kernel

private theorem ok_root_2_11_10_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_11.l.l T5_10.r.r suffix1926 = some suffix1939 := by decide +kernel

private theorem ok_root_2_11_10_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_11.l.r T5_10.r.l suffix1939 = some suffix1972 := by decide +kernel

private theorem ok_root_2_11_10_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_11.l.r T5_10.r.r suffix1972 = some suffix2005 := by decide +kernel

private theorem ok_root_2_11_10_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_11.l.l T5_10.r.l suffix2005 = some suffix2012 := by decide +kernel

private theorem ok_root_2_11_10_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_11.l.l T5_10.r.r suffix2012 = some suffix2013 := by decide +kernel

private theorem ok_root_2_11_10_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_11.l.r T5_10.r.l suffix2013 = some suffix2046 := by decide +kernel

private theorem ok_root_2_11_10_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_11.l.r T5_10.r.r suffix2046 = some suffix2078 := by decide +kernel

private theorem ok_root_2_11_10_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_11.l.l T5_10.r.l suffix2078 = some suffix2079 := by decide +kernel

private theorem ok_root_2_11_10_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_11.l.l T5_10.r.r suffix2079 = some suffix2080 := by decide +kernel

private theorem ok_root_2_11_10_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_11.l.r T5_10.r.l suffix2080 = some suffix2081 := by decide +kernel

private theorem ok_root_2_11_10_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_11.l.r T5_10.r.r suffix2081 = some suffix2082 := by decide +kernel

private theorem ok_root_2_11_10_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_11.l.l T5_10.r.l suffix2082 = some suffix2082 := by decide +kernel

private theorem ok_root_2_11_10_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_11.l.l T5_10.r.r suffix2082 = some suffix2082 := by decide +kernel

private theorem ok_root_2_11_10_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_11.l.r T5_10.r.l suffix2082 = some suffix2083 := by decide +kernel

private theorem ok_root_2_11_10_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_11.l.r T5_10.r.r suffix2083 = some suffix2084 := by decide +kernel

private theorem ok_root_2_11_10_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_11.l.l T5_10.r.l suffix2084 = some suffix2085 := by decide +kernel

private theorem ok_root_2_11_10_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_11.l.l T5_10.r.r suffix2085 = some suffix2086 := by decide +kernel

private theorem ok_root_2_11_10_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_11.l.r T5_10.r.l suffix2086 = some suffix2114 := by decide +kernel

private theorem ok_root_2_11_10_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_11.l.r T5_10.r.r suffix2114 = some suffix2137 := by decide +kernel

private theorem ok_root_2_11_10_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_11.l.l T5_10.r.l suffix2137 = some suffix2138 := by decide +kernel

private theorem ok_root_2_11_10_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_11.l.l T5_10.r.r suffix2138 = some suffix2139 := by decide +kernel

private theorem ok_root_2_11_10_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_11.l.r T5_10.r.l suffix2139 = some suffix2158 := by decide +kernel

private theorem ok_root_2_11_10_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_11.l.r T5_10.r.r suffix2158 = some suffix2175 := by decide +kernel

private theorem ok_root_2_11_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_7.r T3_2.r T4_11.l T5_10.r suffix1791 = some suffix2175 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_7.r T3_2.r T4_11.l T5_10.r suffix1792 = some suffix2175
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2078)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1809)
            · exact ok_root_2_11_10_b13_b0
            · exact ok_root_2_11_10_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1848)
            · exact ok_root_2_11_10_b13_b2
            · exact ok_root_2_11_10_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1881)
            · exact ok_root_2_11_10_b13_b4
            · exact ok_root_2_11_10_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
            · exact ok_root_2_11_10_b13_b6
            · exact ok_root_2_11_10_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2005)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
            · exact ok_root_2_11_10_b13_b8
            · exact ok_root_2_11_10_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1972)
            · exact ok_root_2_11_10_b13_b10
            · exact ok_root_2_11_10_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2012)
            · exact ok_root_2_11_10_b13_b12
            · exact ok_root_2_11_10_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2046)
            · exact ok_root_2_11_10_b13_b14
            · exact ok_root_2_11_10_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2084)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2079)
            · exact ok_root_2_11_10_b13_b16
            · exact ok_root_2_11_10_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2081)
            · exact ok_root_2_11_10_b13_b18
            · exact ok_root_2_11_10_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2082)
            · exact ok_root_2_11_10_b13_b20
            · exact ok_root_2_11_10_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2083)
            · exact ok_root_2_11_10_b13_b22
            · exact ok_root_2_11_10_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2085)
            · exact ok_root_2_11_10_b13_b24
            · exact ok_root_2_11_10_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
            · exact ok_root_2_11_10_b13_b26
            · exact ok_root_2_11_10_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_2_11_10_b13_b28
            · exact ok_root_2_11_10_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
            · exact ok_root_2_11_10_b13_b30
            · exact ok_root_2_11_10_b13_b31

private theorem ok_root_2_11_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_7.r T3_2.r T4_11.r T5_10.l suffix2175 = some suffix2263 := by decide +kernel

private theorem ok_root_2_11_10_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_11.r.l T5_10.r.l suffix2264 = some suffix2297 := by decide +kernel

private theorem ok_root_2_11_10_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_11.r.l T5_10.r.r suffix2297 = some suffix2330 := by decide +kernel

private theorem ok_root_2_11_10_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_11.r.r T5_10.r.l suffix2330 = some suffix2362 := by decide +kernel

private theorem ok_root_2_11_10_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_11.r.r T5_10.r.r suffix2362 = some suffix2395 := by decide +kernel

private theorem ok_root_2_11_10_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_11.r.l T5_10.r.l suffix2395 = some suffix2428 := by decide +kernel

private theorem ok_root_2_11_10_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_11.r.l T5_10.r.r suffix2428 = some suffix2461 := by decide +kernel

private theorem ok_root_2_11_10_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_11.r.r T5_10.r.l suffix2461 = some suffix2462 := by decide +kernel

private theorem ok_root_2_11_10_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_11.r.r T5_10.r.r suffix2462 = some suffix2495 := by decide +kernel

private theorem ok_root_2_11_10_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_11.r.l T5_10.r.l suffix2495 = some suffix2528 := by decide +kernel

private theorem ok_root_2_11_10_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_11.r.l T5_10.r.r suffix2528 = some suffix2561 := by decide +kernel

private theorem ok_root_2_11_10_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_11.r.r T5_10.r.l suffix2561 = some suffix2594 := by decide +kernel

private theorem ok_root_2_11_10_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_11.r.r T5_10.r.r suffix2594 = some suffix2627 := by decide +kernel

private theorem ok_root_2_11_10_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_11.r.l T5_10.r.l suffix2627 = some suffix2660 := by decide +kernel

private theorem ok_root_2_11_10_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_11.r.l T5_10.r.r suffix2660 = some suffix2693 := by decide +kernel

private theorem ok_root_2_11_10_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_11.r.r T5_10.r.l suffix2693 = some suffix2726 := by decide +kernel

private theorem ok_root_2_11_10_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_11.r.r T5_10.r.r suffix2726 = some suffix2759 := by decide +kernel

private theorem ok_root_2_11_10_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_11.r.l T5_10.r.l suffix2759 = some suffix2760 := by decide +kernel

private theorem ok_root_2_11_10_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_11.r.l T5_10.r.r suffix2760 = some suffix2761 := by decide +kernel

private theorem ok_root_2_11_10_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_11.r.r T5_10.r.l suffix2761 = some suffix2762 := by decide +kernel

private theorem ok_root_2_11_10_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_11.r.r T5_10.r.r suffix2762 = some suffix2763 := by decide +kernel

private theorem ok_root_2_11_10_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_11.r.l T5_10.r.l suffix2763 = some suffix2764 := by decide +kernel

private theorem ok_root_2_11_10_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_11.r.l T5_10.r.r suffix2764 = some suffix2765 := by decide +kernel

private theorem ok_root_2_11_10_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_11.r.r T5_10.r.l suffix2765 = some suffix2766 := by decide +kernel

private theorem ok_root_2_11_10_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_11.r.r T5_10.r.r suffix2766 = some suffix2767 := by decide +kernel

private theorem ok_root_2_11_10_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_11.r.l T5_10.r.l suffix2767 = some suffix2800 := by decide +kernel

private theorem ok_root_2_11_10_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_11.r.l T5_10.r.r suffix2800 = some suffix2833 := by decide +kernel

private theorem ok_root_2_11_10_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_11.r.r T5_10.r.l suffix2833 = some suffix2834 := by decide +kernel

private theorem ok_root_2_11_10_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_11.r.r T5_10.r.r suffix2834 = some suffix2867 := by decide +kernel

private theorem ok_root_2_11_10_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_11.r.l T5_10.r.l suffix2867 = some suffix2898 := by decide +kernel

private theorem ok_root_2_11_10_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_11.r.l T5_10.r.r suffix2898 = some suffix2931 := by decide +kernel

private theorem ok_root_2_11_10_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_11.r.r T5_10.r.l suffix2931 = some suffix2962 := by decide +kernel

private theorem ok_root_2_11_10_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_11.r.r T5_10.r.r suffix2962 = some suffix2995 := by decide +kernel

private theorem ok_root_2_11_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_7.r T3_2.r T4_11.r T5_10.r suffix2263 = some suffix2995 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_7.r T3_2.r T4_11.r T5_10.r suffix2264 = some suffix2995
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2395)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
            · exact ok_root_2_11_10_b15_b0
            · exact ok_root_2_11_10_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2362)
            · exact ok_root_2_11_10_b15_b2
            · exact ok_root_2_11_10_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2428)
            · exact ok_root_2_11_10_b15_b4
            · exact ok_root_2_11_10_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
            · exact ok_root_2_11_10_b15_b6
            · exact ok_root_2_11_10_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2528)
            · exact ok_root_2_11_10_b15_b8
            · exact ok_root_2_11_10_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2594)
            · exact ok_root_2_11_10_b15_b10
            · exact ok_root_2_11_10_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_2_11_10_b15_b12
            · exact ok_root_2_11_10_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_2_11_10_b15_b14
            · exact ok_root_2_11_10_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2760)
            · exact ok_root_2_11_10_b15_b16
            · exact ok_root_2_11_10_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2762)
            · exact ok_root_2_11_10_b15_b18
            · exact ok_root_2_11_10_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2764)
            · exact ok_root_2_11_10_b15_b20
            · exact ok_root_2_11_10_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2766)
            · exact ok_root_2_11_10_b15_b22
            · exact ok_root_2_11_10_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2800)
            · exact ok_root_2_11_10_b15_b24
            · exact ok_root_2_11_10_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
            · exact ok_root_2_11_10_b15_b26
            · exact ok_root_2_11_10_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2898)
            · exact ok_root_2_11_10_b15_b28
            · exact ok_root_2_11_10_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2962)
            · exact ok_root_2_11_10_b15_b30
            · exact ok_root_2_11_10_b15_b31

private theorem ok_root_2_11_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_7.l T3_2.l T4_11.l T5_10.l suffix2995 = some suffix2996 := by decide +kernel

private theorem ok_root_2_11_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_7.l T3_2.l T4_11.l T5_10.r suffix2996 = some suffix2997 := by decide +kernel

private theorem ok_root_2_11_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_7.l T3_2.l T4_11.r T5_10.l suffix2997 = some suffix2997 := by decide +kernel

private theorem ok_root_2_11_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_7.l T3_2.l T4_11.r T5_10.r suffix2997 = some suffix2997 := by decide +kernel

private theorem ok_root_2_11_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_7.l T3_2.r T4_11.l T5_10.l suffix2997 = some suffix2997 := by decide +kernel

private theorem ok_root_2_11_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_7.l T3_2.r T4_11.l T5_10.r suffix2997 = some suffix2997 := by decide +kernel

private theorem ok_root_2_11_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_7.l T3_2.r T4_11.r T5_10.l suffix2997 = some suffix2997 := by decide +kernel

private theorem ok_root_2_11_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_7.l T3_2.r T4_11.r T5_10.r suffix2997 = some suffix2998 := by decide +kernel

private theorem ok_root_2_11_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_7.r T3_2.l T4_11.l T5_10.l suffix2998 = some suffix2999 := by decide +kernel

private theorem ok_root_2_11_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_7.r T3_2.l T4_11.l T5_10.r suffix2999 = some suffix3000 := by decide +kernel

private theorem ok_root_2_11_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_7.r T3_2.l T4_11.r T5_10.l suffix3000 = some suffix3001 := by decide +kernel

private theorem ok_root_2_11_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_7.r T3_2.l T4_11.r T5_10.r suffix3001 = some suffix3002 := by decide +kernel

private theorem ok_root_2_11_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_7.r T3_2.r T4_11.l T5_10.l suffix3002 = some suffix3003 := by decide +kernel

private theorem ok_root_2_11_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_7.r T3_2.r T4_11.l T5_10.r suffix3003 = some suffix3004 := by decide +kernel

private theorem ok_root_2_11_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_7.r T3_2.r T4_11.r T5_10.l suffix3004 = some suffix3005 := by decide +kernel

private theorem ok_root_2_11_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_7.r T3_2.r T4_11.r T5_10.r suffix3005 = some suffix3006 := by decide +kernel

private theorem ok_root_2_11_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_7.v).add T3_2.v).add T4_11.v).add T5_10.v) T1_3 T2_7 T3_2 T4_11 T5_10 suffix716 = some suffix3006 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_7 T3_2 T4_11 T5_10 suffix717 = some suffix3006
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2995)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix800)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
            · exact ok_root_2_11_10_b0
            · exact ok_root_2_11_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix804)
            · exact ok_root_2_11_10_b2
            · exact ok_root_2_11_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix846)
            · exact ok_root_2_11_10_b4
            · exact ok_root_2_11_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix858)
            · exact ok_root_2_11_10_b6
            · exact ok_root_2_11_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1024)
            · exact ok_root_2_11_10_b8
            · exact ok_root_2_11_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
            · exact ok_root_2_11_10_b10
            · exact ok_root_2_11_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1791)
            · exact ok_root_2_11_10_b12
            · exact ok_root_2_11_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2263)
            · exact ok_root_2_11_10_b14
            · exact ok_root_2_11_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
            · exact ok_root_2_11_10_b16
            · exact ok_root_2_11_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2997)
            · exact ok_root_2_11_10_b18
            · exact ok_root_2_11_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2997)
            · exact ok_root_2_11_10_b20
            · exact ok_root_2_11_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2997)
            · exact ok_root_2_11_10_b22
            · exact ok_root_2_11_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
            · exact ok_root_2_11_10_b24
            · exact ok_root_2_11_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3001)
            · exact ok_root_2_11_10_b26
            · exact ok_root_2_11_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3003)
            · exact ok_root_2_11_10_b28
            · exact ok_root_2_11_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3005)
            · exact ok_root_2_11_10_b30
            · exact ok_root_2_11_10_b31

private theorem ok_root_2_11_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.l T4_11.l T5_11.l suffix3007 = some suffix3010 := by decide +kernel

private theorem ok_root_2_11_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.l T4_11.l T5_11.r suffix3010 = some suffix3010 := by decide +kernel

private theorem ok_root_2_11_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.l T4_11.r T5_11.l suffix3010 = some suffix3032 := by decide +kernel

private theorem ok_root_2_11_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.l T4_11.r T5_11.r suffix3032 = some suffix3033 := by decide +kernel

private theorem ok_root_2_11_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.r T4_11.l T5_11.l suffix3033 = some suffix3035 := by decide +kernel

private theorem ok_root_2_11_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.r T4_11.l T5_11.r suffix3035 = some suffix3035 := by decide +kernel

private theorem ok_root_2_11_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.r T4_11.r T5_11.l suffix3035 = some suffix3048 := by decide +kernel

private theorem ok_root_2_11_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.r T4_11.r T5_11.r suffix3048 = some suffix3049 := by decide +kernel

private theorem ok_root_2_11_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.l T4_11.l T5_11.l suffix3049 = some suffix3080 := by decide +kernel

private theorem ok_root_2_11_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.l T4_11.l T5_11.r suffix3080 = some suffix3080 := by decide +kernel

private theorem ok_root_2_11_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.l T4_11.r T5_11.l suffix3080 = some suffix3187 := by decide +kernel

private theorem ok_root_2_11_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.l T4_11.r T5_11.r suffix3187 = some suffix3188 := by decide +kernel

private theorem ok_root_2_11_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.r T4_11.l T5_11.l suffix3188 = some suffix3225 := by decide +kernel

private theorem ok_root_2_11_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.r T4_11.l T5_11.r suffix3225 = some suffix3225 := by decide +kernel

private theorem ok_root_2_11_11_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_11.r.l T5_11.l.l suffix3226 = some suffix3259 := by decide +kernel

private theorem ok_root_2_11_11_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_11.r.l T5_11.l.r suffix3259 = some suffix3260 := by decide +kernel

private theorem ok_root_2_11_11_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_11.r.r T5_11.l.l suffix3260 = some suffix3293 := by decide +kernel

private theorem ok_root_2_11_11_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_11.r.r T5_11.l.r suffix3293 = some suffix3294 := by decide +kernel

private theorem ok_root_2_11_11_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_11.r.l T5_11.l.l suffix3294 = some suffix3323 := by decide +kernel

private theorem ok_root_2_11_11_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_11.r.l T5_11.l.r suffix3323 = some suffix3324 := by decide +kernel

private theorem ok_root_2_11_11_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_11.r.r T5_11.l.l suffix3324 = some suffix3357 := by decide +kernel

private theorem ok_root_2_11_11_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_11.r.r T5_11.l.r suffix3357 = some suffix3358 := by decide +kernel

private theorem ok_root_2_11_11_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_11.r.l T5_11.l.l suffix3358 = some suffix3391 := by decide +kernel

private theorem ok_root_2_11_11_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_11.r.l T5_11.l.r suffix3391 = some suffix3392 := by decide +kernel

private theorem ok_root_2_11_11_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_11.r.r T5_11.l.l suffix3392 = some suffix3425 := by decide +kernel

private theorem ok_root_2_11_11_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_11.r.r T5_11.l.r suffix3425 = some suffix3426 := by decide +kernel

private theorem ok_root_2_11_11_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_11.r.l T5_11.l.l suffix3426 = some suffix3459 := by decide +kernel

private theorem ok_root_2_11_11_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_11.r.l T5_11.l.r suffix3459 = some suffix3460 := by decide +kernel

private theorem ok_root_2_11_11_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_11.r.r T5_11.l.l suffix3460 = some suffix3493 := by decide +kernel

private theorem ok_root_2_11_11_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_11.r.r T5_11.l.r suffix3493 = some suffix3526 := by decide +kernel

private theorem ok_root_2_11_11_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_11.r.l T5_11.l.l suffix3526 = some suffix3527 := by decide +kernel

private theorem ok_root_2_11_11_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_11.r.l T5_11.l.r suffix3527 = some suffix3528 := by decide +kernel

private theorem ok_root_2_11_11_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_11.r.r T5_11.l.l suffix3528 = some suffix3529 := by decide +kernel

private theorem ok_root_2_11_11_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_11.r.r T5_11.l.r suffix3529 = some suffix3530 := by decide +kernel

private theorem ok_root_2_11_11_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_11.r.l T5_11.l.l suffix3530 = some suffix3531 := by decide +kernel

private theorem ok_root_2_11_11_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_11.r.l T5_11.l.r suffix3531 = some suffix3531 := by decide +kernel

private theorem ok_root_2_11_11_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_11.r.r T5_11.l.l suffix3531 = some suffix3532 := by decide +kernel

private theorem ok_root_2_11_11_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_11.r.r T5_11.l.r suffix3532 = some suffix3533 := by decide +kernel

private theorem ok_root_2_11_11_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_11.r.l T5_11.l.l suffix3533 = some suffix3534 := by decide +kernel

private theorem ok_root_2_11_11_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_11.r.l T5_11.l.r suffix3534 = some suffix3535 := by decide +kernel

private theorem ok_root_2_11_11_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_11.r.r T5_11.l.l suffix3535 = some suffix3536 := by decide +kernel

private theorem ok_root_2_11_11_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_11.r.r T5_11.l.r suffix3536 = some suffix3537 := by decide +kernel

private theorem ok_root_2_11_11_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_11.r.l T5_11.l.l suffix3537 = some suffix3538 := by decide +kernel

private theorem ok_root_2_11_11_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_11.r.l T5_11.l.r suffix3538 = some suffix3539 := by decide +kernel

private theorem ok_root_2_11_11_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_11.r.r T5_11.l.l suffix3539 = some suffix3572 := by decide +kernel

private theorem ok_root_2_11_11_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_11.r.r T5_11.l.r suffix3572 = some suffix3573 := by decide +kernel

private theorem ok_root_2_11_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.r T4_11.r T5_11.l suffix3225 = some suffix3573 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_7.r T3_2.r T4_11.r T5_11.l suffix3226 = some suffix3573
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3358)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3259)
            · exact ok_root_2_11_11_b14_b0
            · exact ok_root_2_11_11_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
            · exact ok_root_2_11_11_b14_b2
            · exact ok_root_2_11_11_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
            · exact ok_root_2_11_11_b14_b4
            · exact ok_root_2_11_11_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3357)
            · exact ok_root_2_11_11_b14_b6
            · exact ok_root_2_11_11_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3426)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3391)
            · exact ok_root_2_11_11_b14_b8
            · exact ok_root_2_11_11_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3425)
            · exact ok_root_2_11_11_b14_b10
            · exact ok_root_2_11_11_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3459)
            · exact ok_root_2_11_11_b14_b12
            · exact ok_root_2_11_11_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3493)
            · exact ok_root_2_11_11_b14_b14
            · exact ok_root_2_11_11_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3533)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3530)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3527)
            · exact ok_root_2_11_11_b14_b16
            · exact ok_root_2_11_11_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3529)
            · exact ok_root_2_11_11_b14_b18
            · exact ok_root_2_11_11_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3531)
            · exact ok_root_2_11_11_b14_b20
            · exact ok_root_2_11_11_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3532)
            · exact ok_root_2_11_11_b14_b22
            · exact ok_root_2_11_11_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3537)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3535)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3534)
            · exact ok_root_2_11_11_b14_b24
            · exact ok_root_2_11_11_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
            · exact ok_root_2_11_11_b14_b26
            · exact ok_root_2_11_11_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3538)
            · exact ok_root_2_11_11_b14_b28
            · exact ok_root_2_11_11_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3572)
            · exact ok_root_2_11_11_b14_b30
            · exact ok_root_2_11_11_b14_b31

private theorem ok_root_2_11_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.r T4_11.r T5_11.r suffix3573 = some suffix3574 := by decide +kernel

private theorem ok_root_2_11_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.l T4_11.l T5_11.l suffix3574 = some suffix3574 := by decide +kernel

private theorem ok_root_2_11_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.l T4_11.l T5_11.r suffix3574 = some suffix3574 := by decide +kernel

private theorem ok_root_2_11_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.l T4_11.r T5_11.l suffix3574 = some suffix3574 := by decide +kernel

private theorem ok_root_2_11_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.l T4_11.r T5_11.r suffix3574 = some suffix3574 := by decide +kernel

private theorem ok_root_2_11_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.r T4_11.l T5_11.l suffix3574 = some suffix3574 := by decide +kernel

private theorem ok_root_2_11_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.r T4_11.l T5_11.r suffix3574 = some suffix3574 := by decide +kernel

private theorem ok_root_2_11_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.r T4_11.r T5_11.l suffix3574 = some suffix3574 := by decide +kernel

private theorem ok_root_2_11_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.r T4_11.r T5_11.r suffix3574 = some suffix3574 := by decide +kernel

private theorem ok_root_2_11_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.l T4_11.l T5_11.l suffix3574 = some suffix3575 := by decide +kernel

private theorem ok_root_2_11_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.l T4_11.l T5_11.r suffix3575 = some suffix3575 := by decide +kernel

private theorem ok_root_2_11_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.l T4_11.r T5_11.l suffix3575 = some suffix3576 := by decide +kernel

private theorem ok_root_2_11_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.l T4_11.r T5_11.r suffix3576 = some suffix3576 := by decide +kernel

private theorem ok_root_2_11_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.r T4_11.l T5_11.l suffix3576 = some suffix3577 := by decide +kernel

private theorem ok_root_2_11_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.r T4_11.l T5_11.r suffix3577 = some suffix3577 := by decide +kernel

private theorem ok_root_2_11_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.r T4_11.r T5_11.l suffix3577 = some suffix3578 := by decide +kernel

private theorem ok_root_2_11_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.r T4_11.r T5_11.r suffix3578 = some suffix3579 := by decide +kernel

private theorem ok_root_2_11_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_7.v).add T3_2.v).add T4_11.v).add T5_11.v) T1_3 T2_7 T3_2 T4_11 T5_11 suffix3006 = some suffix3579 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_7 T3_2 T4_11 T5_11 suffix3007 = some suffix3579
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3049)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3033)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
            · exact ok_root_2_11_11_b0
            · exact ok_root_2_11_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
            · exact ok_root_2_11_11_b2
            · exact ok_root_2_11_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
            · exact ok_root_2_11_11_b4
            · exact ok_root_2_11_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3048)
            · exact ok_root_2_11_11_b6
            · exact ok_root_2_11_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3188)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3080)
            · exact ok_root_2_11_11_b8
            · exact ok_root_2_11_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3187)
            · exact ok_root_2_11_11_b10
            · exact ok_root_2_11_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
            · exact ok_root_2_11_11_b12
            · exact ok_root_2_11_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3573)
            · exact ok_root_2_11_11_b14
            · exact ok_root_2_11_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
            · exact ok_root_2_11_11_b16
            · exact ok_root_2_11_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
            · exact ok_root_2_11_11_b18
            · exact ok_root_2_11_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
            · exact ok_root_2_11_11_b20
            · exact ok_root_2_11_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
            · exact ok_root_2_11_11_b22
            · exact ok_root_2_11_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3575)
            · exact ok_root_2_11_11_b24
            · exact ok_root_2_11_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
            · exact ok_root_2_11_11_b26
            · exact ok_root_2_11_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3577)
            · exact ok_root_2_11_11_b28
            · exact ok_root_2_11_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3578)
            · exact ok_root_2_11_11_b30
            · exact ok_root_2_11_11_b31

private theorem ok_root_2_11 : run_root_2 T4_11 suffix708 = some suffix3579 := by
  have h12 : allH [] run_root_2_11 suffix3579 = some suffix3579 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix55 = some suffix3579 := by
  have h12 : allH [] run_root_2 suffix3579 = some suffix3579 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_7.v).add T3_3.v).add v.v) T1_3 T2_7 T3_3 v L5

private noncomputable def run_root_3_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_7.v).add T3_3.v).add T4_0.v).add v.v) T1_3 T2_7 T3_3 T4_0 v

private theorem ok_root_3_0_0 : run_root_3_0 T5_0 suffix3579 = some suffix3583 := by decide +kernel

private theorem ok_root_3_0_1 : run_root_3_0 T5_1 suffix3583 = some suffix3583 := by decide +kernel

private theorem ok_root_3_0_2 : run_root_3_0 T5_2 suffix3583 = some suffix3583 := by decide +kernel

private theorem ok_root_3_0_3 : run_root_3_0 T5_3 suffix3583 = some suffix3583 := by decide +kernel

private theorem ok_root_3_0_4 : run_root_3_0 T5_4 suffix3583 = some suffix3583 := by decide +kernel

private theorem ok_root_3_0_5 : run_root_3_0 T5_5 suffix3583 = some suffix3583 := by decide +kernel

private theorem ok_root_3_0_6 : run_root_3_0 T5_6 suffix3583 = some suffix3583 := by decide +kernel

private theorem ok_root_3_0_7 : run_root_3_0 T5_7 suffix3583 = some suffix3583 := by decide +kernel

private theorem ok_root_3_0_8 : run_root_3_0 T5_8 suffix3583 = some suffix3583 := by decide +kernel

private theorem ok_root_3_0_9 : run_root_3_0 T5_9 suffix3583 = some suffix3584 := by decide +kernel

private theorem ok_root_3_0_10 : run_root_3_0 T5_10 suffix3584 = some suffix3735 := by decide +kernel

private theorem ok_root_3_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.l T3_3.l T4_0.l T5_11.l suffix3736 = some suffix3741 := by decide +kernel

private theorem ok_root_3_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.l T3_3.l T4_0.l T5_11.r suffix3741 = some suffix3742 := by decide +kernel

private theorem ok_root_3_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.l T3_3.l T4_0.r T5_11.l suffix3742 = some suffix3743 := by decide +kernel

private theorem ok_root_3_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.l T3_3.l T4_0.r T5_11.r suffix3743 = some suffix3744 := by decide +kernel

private theorem ok_root_3_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.l T3_3.r T4_0.l T5_11.l suffix3744 = some suffix3744 := by decide +kernel

private theorem ok_root_3_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.l T3_3.r T4_0.l T5_11.r suffix3744 = some suffix3744 := by decide +kernel

private theorem ok_root_3_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.l T3_3.r T4_0.r T5_11.l suffix3744 = some suffix3745 := by decide +kernel

private theorem ok_root_3_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.l T3_3.r T4_0.r T5_11.r suffix3745 = some suffix3745 := by decide +kernel

private theorem ok_root_3_0_11_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_3.l.l T4_0.l.l T5_11.l.l suffix3746 = some suffix3779 := by decide +kernel

private theorem ok_root_3_0_11_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_3.l.l T4_0.l.l T5_11.l.r suffix3779 = some suffix3780 := by decide +kernel

private theorem ok_root_3_0_11_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_3.l.l T4_0.l.r T5_11.l.l suffix3780 = some suffix3809 := by decide +kernel

private theorem ok_root_3_0_11_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_3.l.l T4_0.l.r T5_11.l.r suffix3809 = some suffix3810 := by decide +kernel

private theorem ok_root_3_0_11_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_3.l.r T4_0.l.l T5_11.l.l suffix3810 = some suffix3811 := by decide +kernel

private theorem ok_root_3_0_11_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_3.l.r T4_0.l.l T5_11.l.r suffix3811 = some suffix3812 := by decide +kernel

private theorem ok_root_3_0_11_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_3.l.r T4_0.l.r T5_11.l.l suffix3812 = some suffix3813 := by decide +kernel

private theorem ok_root_3_0_11_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_3.l.r T4_0.l.r T5_11.l.r suffix3813 = some suffix3814 := by decide +kernel

private theorem ok_root_3_0_11_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_3.l.l T4_0.l.l T5_11.l.l suffix3814 = some suffix3847 := by decide +kernel

private theorem ok_root_3_0_11_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_3.l.l T4_0.l.l T5_11.l.r suffix3847 = some suffix3880 := by decide +kernel

private theorem ok_root_3_0_11_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_3.l.l T4_0.l.r T5_11.l.l suffix3880 = some suffix3913 := by decide +kernel

private theorem ok_root_3_0_11_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_3.l.l T4_0.l.r T5_11.l.r suffix3913 = some suffix3946 := by decide +kernel

private theorem ok_root_3_0_11_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_3.l.r T4_0.l.l T5_11.l.l suffix3946 = some suffix3979 := by decide +kernel

private theorem ok_root_3_0_11_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_3.l.r T4_0.l.l T5_11.l.r suffix3979 = some suffix4010 := by decide +kernel

private theorem ok_root_3_0_11_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_3.l.r T4_0.l.r T5_11.l.l suffix4010 = some suffix4043 := by decide +kernel

private theorem ok_root_3_0_11_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_3.l.r T4_0.l.r T5_11.l.r suffix4043 = some suffix4076 := by decide +kernel

private theorem ok_root_3_0_11_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_3.l.l T4_0.l.l T5_11.l.l suffix4076 = some suffix4077 := by decide +kernel

private theorem ok_root_3_0_11_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_3.l.l T4_0.l.l T5_11.l.r suffix4077 = some suffix4078 := by decide +kernel

private theorem ok_root_3_0_11_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_3.l.l T4_0.l.r T5_11.l.l suffix4078 = some suffix4079 := by decide +kernel

private theorem ok_root_3_0_11_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_3.l.l T4_0.l.r T5_11.l.r suffix4079 = some suffix4080 := by decide +kernel

private theorem ok_root_3_0_11_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_3.l.r T4_0.l.l T5_11.l.l suffix4080 = some suffix4081 := by decide +kernel

private theorem ok_root_3_0_11_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_3.l.r T4_0.l.l T5_11.l.r suffix4081 = some suffix4081 := by decide +kernel

private theorem ok_root_3_0_11_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_3.l.r T4_0.l.r T5_11.l.l suffix4081 = some suffix4082 := by decide +kernel

private theorem ok_root_3_0_11_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_3.l.r T4_0.l.r T5_11.l.r suffix4082 = some suffix4083 := by decide +kernel

private theorem ok_root_3_0_11_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_3.l.l T4_0.l.l T5_11.l.l suffix4083 = some suffix4084 := by decide +kernel

private theorem ok_root_3_0_11_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_3.l.l T4_0.l.l T5_11.l.r suffix4084 = some suffix4085 := by decide +kernel

private theorem ok_root_3_0_11_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_3.l.l T4_0.l.r T5_11.l.l suffix4085 = some suffix4086 := by decide +kernel

private theorem ok_root_3_0_11_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_3.l.l T4_0.l.r T5_11.l.r suffix4086 = some suffix4087 := by decide +kernel

private theorem ok_root_3_0_11_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_3.l.r T4_0.l.l T5_11.l.l suffix4087 = some suffix4088 := by decide +kernel

private theorem ok_root_3_0_11_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_3.l.r T4_0.l.l T5_11.l.r suffix4088 = some suffix4089 := by decide +kernel

private theorem ok_root_3_0_11_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_3.l.r T4_0.l.r T5_11.l.l suffix4089 = some suffix4090 := by decide +kernel

private theorem ok_root_3_0_11_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_3.l.r T4_0.l.r T5_11.l.r suffix4090 = some suffix4091 := by decide +kernel

private theorem ok_root_3_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.r T3_3.l T4_0.l T5_11.l suffix3745 = some suffix4091 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_7.r T3_3.l T4_0.l T5_11.l suffix3746 = some suffix4091
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3779)
            · exact ok_root_3_0_11_b8_b0
            · exact ok_root_3_0_11_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3809)
            · exact ok_root_3_0_11_b8_b2
            · exact ok_root_3_0_11_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3811)
            · exact ok_root_3_0_11_b8_b4
            · exact ok_root_3_0_11_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
            · exact ok_root_3_0_11_b8_b6
            · exact ok_root_3_0_11_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3847)
            · exact ok_root_3_0_11_b8_b8
            · exact ok_root_3_0_11_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3913)
            · exact ok_root_3_0_11_b8_b10
            · exact ok_root_3_0_11_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3979)
            · exact ok_root_3_0_11_b8_b12
            · exact ok_root_3_0_11_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
            · exact ok_root_3_0_11_b8_b14
            · exact ok_root_3_0_11_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4083)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4077)
            · exact ok_root_3_0_11_b8_b16
            · exact ok_root_3_0_11_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
            · exact ok_root_3_0_11_b8_b18
            · exact ok_root_3_0_11_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4081)
            · exact ok_root_3_0_11_b8_b20
            · exact ok_root_3_0_11_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4082)
            · exact ok_root_3_0_11_b8_b22
            · exact ok_root_3_0_11_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4087)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4084)
            · exact ok_root_3_0_11_b8_b24
            · exact ok_root_3_0_11_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4086)
            · exact ok_root_3_0_11_b8_b26
            · exact ok_root_3_0_11_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4088)
            · exact ok_root_3_0_11_b8_b28
            · exact ok_root_3_0_11_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4090)
            · exact ok_root_3_0_11_b8_b30
            · exact ok_root_3_0_11_b8_b31

private theorem ok_root_3_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.r T3_3.l T4_0.l T5_11.r suffix4091 = some suffix4107 := by decide +kernel

private theorem ok_root_3_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.r T3_3.l T4_0.r T5_11.l suffix4107 = some suffix4222 := by decide +kernel

private theorem ok_root_3_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.r T3_3.l T4_0.r T5_11.r suffix4222 = some suffix4239 := by decide +kernel

private theorem ok_root_3_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.r T3_3.r T4_0.l T5_11.l suffix4239 = some suffix4252 := by decide +kernel

private theorem ok_root_3_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.r T3_3.r T4_0.l T5_11.r suffix4252 = some suffix4255 := by decide +kernel

private theorem ok_root_3_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.r T3_3.r T4_0.r T5_11.l suffix4255 = some suffix4268 := by decide +kernel

private theorem ok_root_3_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.r T3_3.r T4_0.r T5_11.r suffix4268 = some suffix4276 := by decide +kernel

private theorem ok_root_3_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.l T3_3.l T4_0.l T5_11.l suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_3_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.l T3_3.l T4_0.l T5_11.r suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_3_0_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.l T3_3.l T4_0.r T5_11.l suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_3_0_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.l T3_3.l T4_0.r T5_11.r suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_3_0_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.l T3_3.r T4_0.l T5_11.l suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_3_0_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.l T3_3.r T4_0.l T5_11.r suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_3_0_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.l T3_3.r T4_0.r T5_11.l suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_3_0_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.l T3_3.r T4_0.r T5_11.r suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_3_0_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.r T3_3.l T4_0.l T5_11.l suffix4276 = some suffix4277 := by decide +kernel

private theorem ok_root_3_0_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.r T3_3.l T4_0.l T5_11.r suffix4277 = some suffix4278 := by decide +kernel

private theorem ok_root_3_0_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.r T3_3.l T4_0.r T5_11.l suffix4278 = some suffix4279 := by decide +kernel

private theorem ok_root_3_0_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.r T3_3.l T4_0.r T5_11.r suffix4279 = some suffix4280 := by decide +kernel

private theorem ok_root_3_0_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.r T3_3.r T4_0.l T5_11.l suffix4280 = some suffix4281 := by decide +kernel

private theorem ok_root_3_0_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.r T3_3.r T4_0.l T5_11.r suffix4281 = some suffix4281 := by decide +kernel

private theorem ok_root_3_0_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.r T3_3.r T4_0.r T5_11.l suffix4281 = some suffix4282 := by decide +kernel

private theorem ok_root_3_0_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.r T3_3.r T4_0.r T5_11.r suffix4282 = some suffix4283 := by decide +kernel

private theorem ok_root_3_0_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_7.v).add T3_3.v).add T4_0.v).add T5_11.v) T1_3 T2_7 T3_3 T4_0 T5_11 suffix3735 = some suffix4283 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_7 T3_3 T4_0 T5_11 suffix3736 = some suffix4283
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3745)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3744)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3741)
            · exact ok_root_3_0_11_b0
            · exact ok_root_3_0_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3743)
            · exact ok_root_3_0_11_b2
            · exact ok_root_3_0_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3744)
            · exact ok_root_3_0_11_b4
            · exact ok_root_3_0_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3745)
            · exact ok_root_3_0_11_b6
            · exact ok_root_3_0_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4239)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
            · exact ok_root_3_0_11_b8
            · exact ok_root_3_0_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4222)
            · exact ok_root_3_0_11_b10
            · exact ok_root_3_0_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4252)
            · exact ok_root_3_0_11_b12
            · exact ok_root_3_0_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
            · exact ok_root_3_0_11_b14
            · exact ok_root_3_0_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
            · exact ok_root_3_0_11_b16
            · exact ok_root_3_0_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
            · exact ok_root_3_0_11_b18
            · exact ok_root_3_0_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
            · exact ok_root_3_0_11_b20
            · exact ok_root_3_0_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
            · exact ok_root_3_0_11_b22
            · exact ok_root_3_0_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4277)
            · exact ok_root_3_0_11_b24
            · exact ok_root_3_0_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4279)
            · exact ok_root_3_0_11_b26
            · exact ok_root_3_0_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4281)
            · exact ok_root_3_0_11_b28
            · exact ok_root_3_0_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4282)
            · exact ok_root_3_0_11_b30
            · exact ok_root_3_0_11_b31

private theorem ok_root_3_0 : run_root_3 T4_0 suffix3579 = some suffix4283 := by
  have h12 : allH [] run_root_3_0 suffix4283 = some suffix4283 := rfl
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

private theorem ok_root_3_1 : run_root_3 T4_1 suffix4283 = some suffix4293 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix4293 = some suffix4295 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix4295 = some suffix4295 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix4295 = some suffix4295 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix4295 = some suffix4295 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix4295 = some suffix4297 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix4297 = some suffix4297 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix4297 = some suffix4297 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix4297 = some suffix4297 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix4297 = some suffix4299 := by decide +kernel

private noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_7.v).add T3_3.v).add T4_11.v).add v.v) T1_3 T2_7 T3_3 T4_11 v

private theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix4299 = some suffix4299 := by decide +kernel

private theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix4299 = some suffix4299 := by decide +kernel

private theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix4299 = some suffix4299 := by decide +kernel

private theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix4299 = some suffix4299 := by decide +kernel

private theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix4299 = some suffix4299 := by decide +kernel

private theorem ok_root_3_11_5 : run_root_3_11 T5_5 suffix4299 = some suffix4299 := by decide +kernel

private theorem ok_root_3_11_6 : run_root_3_11 T5_6 suffix4299 = some suffix4299 := by decide +kernel

private theorem ok_root_3_11_7 : run_root_3_11 T5_7 suffix4299 = some suffix4299 := by decide +kernel

private theorem ok_root_3_11_8 : run_root_3_11 T5_8 suffix4299 = some suffix4299 := by decide +kernel

private theorem ok_root_3_11_9 : run_root_3_11 T5_9 suffix4299 = some suffix4301 := by decide +kernel

private theorem ok_root_3_11_10 : run_root_3_11 T5_10 suffix4301 = some suffix4516 := by decide +kernel

private theorem ok_root_3_11_11 : run_root_3_11 T5_11 suffix4516 = some suffix4634 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix4299 = some suffix4634 := by
  have h12 : allH [] run_root_3_11 suffix4634 = some suffix4634 := rfl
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

private theorem ok_root_3 : run_root T3_3 suffix3579 = some suffix4634 := by
  have h12 : allH [] run_root_3 suffix4634 = some suffix4634 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix4634 = some suffix4655 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix4655 = some suffix4666 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4666 = some suffix4676 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4676 = some suffix4691 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4691 = some suffix4723 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4723 = some suffix4739 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4739 = some suffix4743 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4743 = some suffix4744 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_3.v).add T2_7.v) T1_3 T2_7 L3 L4 L5 suffix0 = some suffix4744 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_07

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_3_7 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_7 L3 L4 L5 hs_3_7 = true := by
  rw [Replay03_07.original]
  exact Replay03_07.checked
#print axioms sub2_3_7
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_3_7 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
