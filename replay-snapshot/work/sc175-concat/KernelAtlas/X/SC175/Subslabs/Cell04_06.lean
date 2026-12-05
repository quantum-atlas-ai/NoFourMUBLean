import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell04_06
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_6.v).add v.v) T1_4 T2_6 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix46 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_6.v).add T3_1.v).add v.v) T1_4 T2_6 T3_1 v L5

private noncomputable def run_root_1_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_1.v).add T4_0.v).add v.v) T1_4 T2_6 T3_1 T4_0 v

private theorem ok_root_1_0_0 : run_root_1_0 T5_0 suffix46 = some suffix46 := by decide +kernel

private theorem ok_root_1_0_1 : run_root_1_0 T5_1 suffix46 = some suffix49 := by decide +kernel

private theorem ok_root_1_0_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_6.l T3_1.l T4_0.l T5_2.l suffix50 = some suffix61 := by decide +kernel

private theorem ok_root_1_0_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_6.l T3_1.l T4_0.l T5_2.r suffix61 = some suffix182 := by decide +kernel

private theorem ok_root_1_0_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_6.l T3_1.l T4_0.r T5_2.l suffix182 = some suffix183 := by decide +kernel

private theorem ok_root_1_0_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_6.l T3_1.l T4_0.r T5_2.r suffix183 = some suffix184 := by decide +kernel

private theorem ok_root_1_0_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_6.l T3_1.r T4_0.l T5_2.l suffix184 = some suffix185 := by decide +kernel

private theorem ok_root_1_0_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_6.l T3_1.r T4_0.l T5_2.r suffix185 = some suffix320 := by decide +kernel

private theorem ok_root_1_0_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_6.l T3_1.r T4_0.r T5_2.l suffix320 = some suffix320 := by decide +kernel

private theorem ok_root_1_0_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_6.l T3_1.r T4_0.r T5_2.r suffix320 = some suffix327 := by decide +kernel

private theorem ok_root_1_0_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_6.r T3_1.l T4_0.l T5_2.l suffix327 = some suffix328 := by decide +kernel

private theorem ok_root_1_0_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_6.r T3_1.l T4_0.l T5_2.r suffix328 = some suffix337 := by decide +kernel

private theorem ok_root_1_0_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_6.r T3_1.l T4_0.r T5_2.l suffix337 = some suffix337 := by decide +kernel

private theorem ok_root_1_0_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_6.r T3_1.l T4_0.r T5_2.r suffix337 = some suffix338 := by decide +kernel

private theorem ok_root_1_0_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_6.r T3_1.r T4_0.l T5_2.l suffix338 = some suffix339 := by decide +kernel

private theorem ok_root_1_0_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_6.r T3_1.r T4_0.l T5_2.r suffix339 = some suffix345 := by decide +kernel

private theorem ok_root_1_0_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_6.r T3_1.r T4_0.r T5_2.l suffix345 = some suffix345 := by decide +kernel

private theorem ok_root_1_0_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_6.r T3_1.r T4_0.r T5_2.r suffix345 = some suffix346 := by decide +kernel

private theorem ok_root_1_0_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_6.l T3_1.l T4_0.l T5_2.l suffix346 = some suffix363 := by decide +kernel

private theorem ok_root_1_0_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.l T5_2.r.l suffix364 = some suffix365 := by decide +kernel

private theorem ok_root_1_0_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.l T5_2.r.r suffix365 = some suffix366 := by decide +kernel

private theorem ok_root_1_0_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.r T5_2.r.l suffix366 = some suffix367 := by decide +kernel

private theorem ok_root_1_0_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.r T5_2.r.r suffix367 = some suffix368 := by decide +kernel

private theorem ok_root_1_0_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.l T5_2.r.l suffix368 = some suffix401 := by decide +kernel

private theorem ok_root_1_0_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.l T5_2.r.r suffix401 = some suffix434 := by decide +kernel

private theorem ok_root_1_0_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.r T5_2.r.l suffix434 = some suffix467 := by decide +kernel

private theorem ok_root_1_0_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.r T5_2.r.r suffix467 = some suffix500 := by decide +kernel

private theorem ok_root_1_0_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.l T5_2.r.l suffix500 = some suffix501 := by decide +kernel

private theorem ok_root_1_0_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.l T5_2.r.r suffix501 = some suffix502 := by decide +kernel

private theorem ok_root_1_0_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.r T5_2.r.l suffix502 = some suffix503 := by decide +kernel

private theorem ok_root_1_0_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.r T5_2.r.r suffix503 = some suffix504 := by decide +kernel

private theorem ok_root_1_0_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.l T5_2.r.l suffix504 = some suffix537 := by decide +kernel

private theorem ok_root_1_0_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.l T5_2.r.r suffix537 = some suffix570 := by decide +kernel

private theorem ok_root_1_0_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.r T5_2.r.l suffix570 = some suffix602 := by decide +kernel

private theorem ok_root_1_0_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.r T5_2.r.r suffix602 = some suffix635 := by decide +kernel

private theorem ok_root_1_0_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.l T5_2.r.l suffix635 = some suffix636 := by decide +kernel

private theorem ok_root_1_0_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.l T5_2.r.r suffix636 = some suffix637 := by decide +kernel

private theorem ok_root_1_0_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.r T5_2.r.l suffix637 = some suffix638 := by decide +kernel

private theorem ok_root_1_0_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.r T5_2.r.r suffix638 = some suffix639 := by decide +kernel

private theorem ok_root_1_0_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.l T5_2.r.l suffix639 = some suffix665 := by decide +kernel

private theorem ok_root_1_0_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.l T5_2.r.r suffix665 = some suffix698 := by decide +kernel

private theorem ok_root_1_0_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.r T5_2.r.l suffix698 = some suffix730 := by decide +kernel

private theorem ok_root_1_0_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.r T5_2.r.r suffix730 = some suffix763 := by decide +kernel

private theorem ok_root_1_0_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.l T5_2.r.l suffix763 = some suffix764 := by decide +kernel

private theorem ok_root_1_0_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.l T5_2.r.r suffix764 = some suffix765 := by decide +kernel

private theorem ok_root_1_0_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.r T5_2.r.l suffix765 = some suffix766 := by decide +kernel

private theorem ok_root_1_0_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.r T5_2.r.r suffix766 = some suffix767 := by decide +kernel

private theorem ok_root_1_0_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.l T5_2.r.l suffix767 = some suffix791 := by decide +kernel

private theorem ok_root_1_0_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.l T5_2.r.r suffix791 = some suffix824 := by decide +kernel

private theorem ok_root_1_0_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.r T5_2.r.l suffix824 = some suffix857 := by decide +kernel

private theorem ok_root_1_0_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.r T5_2.r.r suffix857 = some suffix890 := by decide +kernel

private theorem ok_root_1_0_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_6.l T3_1.l T4_0.l T5_2.r suffix363 = some suffix890 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_1.l T4_0.l T5_2.r suffix364 = some suffix890
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
            · exact ok_root_1_0_2_b17_b0
            · exact ok_root_1_0_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix367)
            · exact ok_root_1_0_2_b17_b2
            · exact ok_root_1_0_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix401)
            · exact ok_root_1_0_2_b17_b4
            · exact ok_root_1_0_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix467)
            · exact ok_root_1_0_2_b17_b6
            · exact ok_root_1_0_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix504)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
            · exact ok_root_1_0_2_b17_b8
            · exact ok_root_1_0_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
            · exact ok_root_1_0_2_b17_b10
            · exact ok_root_1_0_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix537)
            · exact ok_root_1_0_2_b17_b12
            · exact ok_root_1_0_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
            · exact ok_root_1_0_2_b17_b14
            · exact ok_root_1_0_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
            · exact ok_root_1_0_2_b17_b16
            · exact ok_root_1_0_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
            · exact ok_root_1_0_2_b17_b18
            · exact ok_root_1_0_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
            · exact ok_root_1_0_2_b17_b20
            · exact ok_root_1_0_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
            · exact ok_root_1_0_2_b17_b22
            · exact ok_root_1_0_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix767)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix764)
            · exact ok_root_1_0_2_b17_b24
            · exact ok_root_1_0_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix766)
            · exact ok_root_1_0_2_b17_b26
            · exact ok_root_1_0_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
            · exact ok_root_1_0_2_b17_b28
            · exact ok_root_1_0_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix857)
            · exact ok_root_1_0_2_b17_b30
            · exact ok_root_1_0_2_b17_b31

private theorem ok_root_1_0_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_6.l T3_1.l T4_0.r T5_2.l suffix890 = some suffix891 := by decide +kernel

private theorem ok_root_1_0_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_6.l T3_1.l T4_0.r T5_2.r suffix891 = some suffix1108 := by decide +kernel

private theorem ok_root_1_0_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_6.l T3_1.r T4_0.l T5_2.l suffix1108 = some suffix1115 := by decide +kernel

private theorem ok_root_1_0_2_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.l T5_2.r.l suffix1116 = some suffix1138 := by decide +kernel

private theorem ok_root_1_0_2_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.l T5_2.r.r suffix1138 = some suffix1171 := by decide +kernel

private theorem ok_root_1_0_2_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.r T5_2.r.l suffix1171 = some suffix1194 := by decide +kernel

private theorem ok_root_1_0_2_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.r T5_2.r.r suffix1194 = some suffix1227 := by decide +kernel

private theorem ok_root_1_0_2_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.l T5_2.r.l suffix1227 = some suffix1228 := by decide +kernel

private theorem ok_root_1_0_2_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.l T5_2.r.r suffix1228 = some suffix1247 := by decide +kernel

private theorem ok_root_1_0_2_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.r T5_2.r.l suffix1247 = some suffix1248 := by decide +kernel

private theorem ok_root_1_0_2_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.r T5_2.r.r suffix1248 = some suffix1272 := by decide +kernel

private theorem ok_root_1_0_2_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.l T5_2.r.l suffix1272 = some suffix1293 := by decide +kernel

private theorem ok_root_1_0_2_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.l T5_2.r.r suffix1293 = some suffix1326 := by decide +kernel

private theorem ok_root_1_0_2_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.r T5_2.r.l suffix1326 = some suffix1350 := by decide +kernel

private theorem ok_root_1_0_2_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.r T5_2.r.r suffix1350 = some suffix1383 := by decide +kernel

private theorem ok_root_1_0_2_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.l T5_2.r.l suffix1383 = some suffix1384 := by decide +kernel

private theorem ok_root_1_0_2_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.l T5_2.r.r suffix1384 = some suffix1395 := by decide +kernel

private theorem ok_root_1_0_2_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.r T5_2.r.l suffix1395 = some suffix1396 := by decide +kernel

private theorem ok_root_1_0_2_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.r T5_2.r.r suffix1396 = some suffix1419 := by decide +kernel

private theorem ok_root_1_0_2_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.l.l T5_2.r.l suffix1419 = some suffix1426 := by decide +kernel

private theorem ok_root_1_0_2_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.l.l T5_2.r.r suffix1426 = some suffix1451 := by decide +kernel

private theorem ok_root_1_0_2_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.l.r T5_2.r.l suffix1451 = some suffix1469 := by decide +kernel

private theorem ok_root_1_0_2_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.l.r T5_2.r.r suffix1469 = some suffix1502 := by decide +kernel

private theorem ok_root_1_0_2_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.l.l T5_2.r.l suffix1502 = some suffix1502 := by decide +kernel

private theorem ok_root_1_0_2_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.l.l T5_2.r.r suffix1502 = some suffix1503 := by decide +kernel

private theorem ok_root_1_0_2_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.l.r T5_2.r.l suffix1503 = some suffix1504 := by decide +kernel

private theorem ok_root_1_0_2_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.l.r T5_2.r.r suffix1504 = some suffix1526 := by decide +kernel

private theorem ok_root_1_0_2_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.l.l T5_2.r.l suffix1526 = some suffix1537 := by decide +kernel

private theorem ok_root_1_0_2_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.l.l T5_2.r.r suffix1537 = some suffix1568 := by decide +kernel

private theorem ok_root_1_0_2_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.l.r T5_2.r.l suffix1568 = some suffix1592 := by decide +kernel

private theorem ok_root_1_0_2_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.l.r T5_2.r.r suffix1592 = some suffix1625 := by decide +kernel

private theorem ok_root_1_0_2_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.l.l T5_2.r.l suffix1625 = some suffix1626 := by decide +kernel

private theorem ok_root_1_0_2_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.l.l T5_2.r.r suffix1626 = some suffix1627 := by decide +kernel

private theorem ok_root_1_0_2_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.l.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.l.r T5_2.r.l suffix1627 = some suffix1628 := by decide +kernel

private theorem ok_root_1_0_2_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_2.r.r.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.l.r T5_2.r.r suffix1628 = some suffix1653 := by decide +kernel

private theorem ok_root_1_0_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_6.l T3_1.r T4_0.l T5_2.r suffix1115 = some suffix1653 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_1.r T4_0.l T5_2.r suffix1116 = some suffix1653
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1419)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1272)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_1_0_2_b21_b0
            · exact ok_root_1_0_2_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
            · exact ok_root_1_0_2_b21_b2
            · exact ok_root_1_0_2_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1228)
            · exact ok_root_1_0_2_b21_b4
            · exact ok_root_1_0_2_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
            · exact ok_root_1_0_2_b21_b6
            · exact ok_root_1_0_2_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1383)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1293)
            · exact ok_root_1_0_2_b21_b8
            · exact ok_root_1_0_2_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
            · exact ok_root_1_0_2_b21_b10
            · exact ok_root_1_0_2_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1384)
            · exact ok_root_1_0_2_b21_b12
            · exact ok_root_1_0_2_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
            · exact ok_root_1_0_2_b21_b14
            · exact ok_root_1_0_2_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1526)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
            · exact ok_root_1_0_2_b21_b16
            · exact ok_root_1_0_2_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1469)
            · exact ok_root_1_0_2_b21_b18
            · exact ok_root_1_0_2_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1502)
            · exact ok_root_1_0_2_b21_b20
            · exact ok_root_1_0_2_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1504)
            · exact ok_root_1_0_2_b21_b22
            · exact ok_root_1_0_2_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
            · exact ok_root_1_0_2_b21_b24
            · exact ok_root_1_0_2_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1592)
            · exact ok_root_1_0_2_b21_b26
            · exact ok_root_1_0_2_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
            · exact ok_root_1_0_2_b21_b28
            · exact ok_root_1_0_2_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
            · exact ok_root_1_0_2_b21_b30
            · exact ok_root_1_0_2_b21_b31

private theorem ok_root_1_0_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_6.l T3_1.r T4_0.r T5_2.l suffix1653 = some suffix1654 := by decide +kernel

private theorem ok_root_1_0_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_6.l T3_1.r T4_0.r T5_2.r suffix1654 = some suffix1894 := by decide +kernel

private theorem ok_root_1_0_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_6.r T3_1.l T4_0.l T5_2.l suffix1894 = some suffix1901 := by decide +kernel

private theorem ok_root_1_0_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_6.r T3_1.l T4_0.l T5_2.r suffix1901 = some suffix2032 := by decide +kernel

private theorem ok_root_1_0_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_6.r T3_1.l T4_0.r T5_2.l suffix2032 = some suffix2033 := by decide +kernel

private theorem ok_root_1_0_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_6.r T3_1.l T4_0.r T5_2.r suffix2033 = some suffix2082 := by decide +kernel

private theorem ok_root_1_0_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_6.r T3_1.r T4_0.l T5_2.l suffix2082 = some suffix2083 := by decide +kernel

private theorem ok_root_1_0_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_6.r T3_1.r T4_0.l T5_2.r suffix2083 = some suffix2206 := by decide +kernel

private theorem ok_root_1_0_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_6.r T3_1.r T4_0.r T5_2.l suffix2206 = some suffix2207 := by decide +kernel

private theorem ok_root_1_0_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_6.r T3_1.r T4_0.r T5_2.r suffix2207 = some suffix2281 := by decide +kernel

private theorem ok_root_1_0_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_1.v).add T4_0.v).add T5_2.v) T1_4 T2_6 T3_1 T4_0 T5_2 suffix49 = some suffix2281 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_6 T3_1 T4_0 T5_2 suffix50 = some suffix2281
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix327)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix184)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix61)
            · exact ok_root_1_0_2_b0
            · exact ok_root_1_0_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix183)
            · exact ok_root_1_0_2_b2
            · exact ok_root_1_0_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix185)
            · exact ok_root_1_0_2_b4
            · exact ok_root_1_0_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix320)
            · exact ok_root_1_0_2_b6
            · exact ok_root_1_0_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix338)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix328)
            · exact ok_root_1_0_2_b8
            · exact ok_root_1_0_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix337)
            · exact ok_root_1_0_2_b10
            · exact ok_root_1_0_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix339)
            · exact ok_root_1_0_2_b12
            · exact ok_root_1_0_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
            · exact ok_root_1_0_2_b14
            · exact ok_root_1_0_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1894)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix363)
            · exact ok_root_1_0_2_b16
            · exact ok_root_1_0_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
            · exact ok_root_1_0_2_b18
            · exact ok_root_1_0_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1115)
            · exact ok_root_1_0_2_b20
            · exact ok_root_1_0_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1654)
            · exact ok_root_1_0_2_b22
            · exact ok_root_1_0_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
            · exact ok_root_1_0_2_b24
            · exact ok_root_1_0_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2033)
            · exact ok_root_1_0_2_b26
            · exact ok_root_1_0_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2083)
            · exact ok_root_1_0_2_b28
            · exact ok_root_1_0_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2207)
            · exact ok_root_1_0_2_b30
            · exact ok_root_1_0_2_b31

private theorem ok_root_1_0_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_6.l T3_1.l T4_0.l T5_3.l suffix2282 = some suffix2414 := by decide +kernel

private theorem ok_root_1_0_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_6.l T3_1.l T4_0.l T5_3.r suffix2414 = some suffix2417 := by decide +kernel

private theorem ok_root_1_0_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_6.l T3_1.l T4_0.r T5_3.l suffix2417 = some suffix2424 := by decide +kernel

private theorem ok_root_1_0_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_6.l T3_1.l T4_0.r T5_3.r suffix2424 = some suffix2425 := by decide +kernel

private theorem ok_root_1_0_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_6.l T3_1.r T4_0.l T5_3.l suffix2425 = some suffix2658 := by decide +kernel

private theorem ok_root_1_0_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_6.l T3_1.r T4_0.l T5_3.r suffix2658 = some suffix2665 := by decide +kernel

private theorem ok_root_1_0_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_6.l T3_1.r T4_0.r T5_3.l suffix2665 = some suffix2674 := by decide +kernel

private theorem ok_root_1_0_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_6.l T3_1.r T4_0.r T5_3.r suffix2674 = some suffix2675 := by decide +kernel

private theorem ok_root_1_0_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_6.r T3_1.l T4_0.l T5_3.l suffix2675 = some suffix2678 := by decide +kernel

private theorem ok_root_1_0_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_6.r T3_1.l T4_0.l T5_3.r suffix2678 = some suffix2678 := by decide +kernel

private theorem ok_root_1_0_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_6.r T3_1.l T4_0.r T5_3.l suffix2678 = some suffix2679 := by decide +kernel

private theorem ok_root_1_0_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_6.r T3_1.l T4_0.r T5_3.r suffix2679 = some suffix2679 := by decide +kernel

private theorem ok_root_1_0_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_6.r T3_1.r T4_0.l T5_3.l suffix2679 = some suffix2685 := by decide +kernel

private theorem ok_root_1_0_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_6.r T3_1.r T4_0.l T5_3.r suffix2685 = some suffix2686 := by decide +kernel

private theorem ok_root_1_0_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_6.r T3_1.r T4_0.r T5_3.l suffix2686 = some suffix2691 := by decide +kernel

private theorem ok_root_1_0_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_6.r T3_1.r T4_0.r T5_3.r suffix2691 = some suffix2692 := by decide +kernel

private theorem ok_root_1_0_3_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.l T5_3.l.l suffix2693 = some suffix2694 := by decide +kernel

private theorem ok_root_1_0_3_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.l T5_3.l.r suffix2694 = some suffix2695 := by decide +kernel

private theorem ok_root_1_0_3_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.r T5_3.l.l suffix2695 = some suffix2696 := by decide +kernel

private theorem ok_root_1_0_3_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.l.r T5_3.l.r suffix2696 = some suffix2697 := by decide +kernel

private theorem ok_root_1_0_3_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.l T5_3.l.l suffix2697 = some suffix2730 := by decide +kernel

private theorem ok_root_1_0_3_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.l T5_3.l.r suffix2730 = some suffix2760 := by decide +kernel

private theorem ok_root_1_0_3_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.r T5_3.l.l suffix2760 = some suffix2793 := by decide +kernel

private theorem ok_root_1_0_3_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.l.r T5_3.l.r suffix2793 = some suffix2826 := by decide +kernel

private theorem ok_root_1_0_3_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.l T5_3.l.l suffix2826 = some suffix2827 := by decide +kernel

private theorem ok_root_1_0_3_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.l T5_3.l.r suffix2827 = some suffix2828 := by decide +kernel

private theorem ok_root_1_0_3_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.r T5_3.l.l suffix2828 = some suffix2829 := by decide +kernel

private theorem ok_root_1_0_3_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.l.r T5_3.l.r suffix2829 = some suffix2830 := by decide +kernel

private theorem ok_root_1_0_3_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.l T5_3.l.l suffix2830 = some suffix2862 := by decide +kernel

private theorem ok_root_1_0_3_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.l T5_3.l.r suffix2862 = some suffix2879 := by decide +kernel

private theorem ok_root_1_0_3_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.r T5_3.l.l suffix2879 = some suffix2912 := by decide +kernel

private theorem ok_root_1_0_3_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.l.r T5_3.l.r suffix2912 = some suffix2942 := by decide +kernel

private theorem ok_root_1_0_3_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.l T5_3.l.l suffix2942 = some suffix2943 := by decide +kernel

private theorem ok_root_1_0_3_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.l T5_3.l.r suffix2943 = some suffix2944 := by decide +kernel

private theorem ok_root_1_0_3_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.r T5_3.l.l suffix2944 = some suffix2945 := by decide +kernel

private theorem ok_root_1_0_3_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.l.r T5_3.l.r suffix2945 = some suffix2946 := by decide +kernel

private theorem ok_root_1_0_3_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.l T5_3.l.l suffix2946 = some suffix2979 := by decide +kernel

private theorem ok_root_1_0_3_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.l T5_3.l.r suffix2979 = some suffix3012 := by decide +kernel

private theorem ok_root_1_0_3_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.r T5_3.l.l suffix3012 = some suffix3045 := by decide +kernel

private theorem ok_root_1_0_3_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.l.r T5_3.l.r suffix3045 = some suffix3078 := by decide +kernel

private theorem ok_root_1_0_3_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.l T5_3.l.l suffix3078 = some suffix3079 := by decide +kernel

private theorem ok_root_1_0_3_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.l T5_3.l.r suffix3079 = some suffix3080 := by decide +kernel

private theorem ok_root_1_0_3_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.r T5_3.l.l suffix3080 = some suffix3081 := by decide +kernel

private theorem ok_root_1_0_3_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.l.r T5_3.l.r suffix3081 = some suffix3082 := by decide +kernel

private theorem ok_root_1_0_3_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.l T5_3.l.l suffix3082 = some suffix3115 := by decide +kernel

private theorem ok_root_1_0_3_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.l T5_3.l.r suffix3115 = some suffix3141 := by decide +kernel

private theorem ok_root_1_0_3_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.r T5_3.l.l suffix3141 = some suffix3174 := by decide +kernel

private theorem ok_root_1_0_3_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.l.r T5_3.l.r suffix3174 = some suffix3207 := by decide +kernel

private theorem ok_root_1_0_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.r T2_6.l T3_1.l T4_0.l T5_3.l suffix2692 = some suffix3207 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_1.l T4_0.l T5_3.l suffix2693 = some suffix3207
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2942)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2826)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2694)
            · exact ok_root_1_0_3_b16_b0
            · exact ok_root_1_0_3_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2696)
            · exact ok_root_1_0_3_b16_b2
            · exact ok_root_1_0_3_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
            · exact ok_root_1_0_3_b16_b4
            · exact ok_root_1_0_3_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
            · exact ok_root_1_0_3_b16_b6
            · exact ok_root_1_0_3_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2830)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
            · exact ok_root_1_0_3_b16_b8
            · exact ok_root_1_0_3_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2829)
            · exact ok_root_1_0_3_b16_b10
            · exact ok_root_1_0_3_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2862)
            · exact ok_root_1_0_3_b16_b12
            · exact ok_root_1_0_3_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2912)
            · exact ok_root_1_0_3_b16_b14
            · exact ok_root_1_0_3_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2943)
            · exact ok_root_1_0_3_b16_b16
            · exact ok_root_1_0_3_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
            · exact ok_root_1_0_3_b16_b18
            · exact ok_root_1_0_3_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
            · exact ok_root_1_0_3_b16_b20
            · exact ok_root_1_0_3_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3045)
            · exact ok_root_1_0_3_b16_b22
            · exact ok_root_1_0_3_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3079)
            · exact ok_root_1_0_3_b16_b24
            · exact ok_root_1_0_3_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3081)
            · exact ok_root_1_0_3_b16_b26
            · exact ok_root_1_0_3_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
            · exact ok_root_1_0_3_b16_b28
            · exact ok_root_1_0_3_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3174)
            · exact ok_root_1_0_3_b16_b30
            · exact ok_root_1_0_3_b16_b31

private theorem ok_root_1_0_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.r T2_6.l T3_1.l T4_0.l T5_3.r suffix3207 = some suffix3336 := by decide +kernel

private theorem ok_root_1_0_3_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.l suffix3337 = some suffix3338 := by decide +kernel

private theorem ok_root_1_0_3_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.r suffix3338 = some suffix3339 := by decide +kernel

private theorem ok_root_1_0_3_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.l suffix3339 = some suffix3340 := by decide +kernel

private theorem ok_root_1_0_3_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.r suffix3340 = some suffix3340 := by decide +kernel

private theorem ok_root_1_0_3_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.l suffix3340 = some suffix3373 := by decide +kernel

private theorem ok_root_1_0_3_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.r suffix3373 = some suffix3404 := by decide +kernel

private theorem ok_root_1_0_3_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.l suffix3404 = some suffix3405 := by decide +kernel

private theorem ok_root_1_0_3_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.r suffix3405 = some suffix3406 := by decide +kernel

private theorem ok_root_1_0_3_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.l suffix3406 = some suffix3407 := by decide +kernel

private theorem ok_root_1_0_3_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.r suffix3407 = some suffix3408 := by decide +kernel

private theorem ok_root_1_0_3_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.l suffix3408 = some suffix3409 := by decide +kernel

private theorem ok_root_1_0_3_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.r suffix3409 = some suffix3409 := by decide +kernel

private theorem ok_root_1_0_3_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.l suffix3409 = some suffix3442 := by decide +kernel

private theorem ok_root_1_0_3_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.r suffix3442 = some suffix3470 := by decide +kernel

private theorem ok_root_1_0_3_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.l suffix3470 = some suffix3471 := by decide +kernel

private theorem ok_root_1_0_3_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.r suffix3471 = some suffix3472 := by decide +kernel

private theorem ok_root_1_0_3_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.l suffix3472 = some suffix3473 := by decide +kernel

private theorem ok_root_1_0_3_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.r suffix3473 = some suffix3474 := by decide +kernel

private theorem ok_root_1_0_3_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.l suffix3474 = some suffix3475 := by decide +kernel

private theorem ok_root_1_0_3_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.r suffix3475 = some suffix3476 := by decide +kernel

private theorem ok_root_1_0_3_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.l suffix3476 = some suffix3509 := by decide +kernel

private theorem ok_root_1_0_3_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.r suffix3509 = some suffix3542 := by decide +kernel

private theorem ok_root_1_0_3_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.l suffix3542 = some suffix3573 := by decide +kernel

private theorem ok_root_1_0_3_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.r suffix3573 = some suffix3603 := by decide +kernel

private theorem ok_root_1_0_3_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.l suffix3603 = some suffix3604 := by decide +kernel

private theorem ok_root_1_0_3_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.r suffix3604 = some suffix3605 := by decide +kernel

private theorem ok_root_1_0_3_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.l suffix3605 = some suffix3606 := by decide +kernel

private theorem ok_root_1_0_3_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.r suffix3606 = some suffix3607 := by decide +kernel

private theorem ok_root_1_0_3_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.l suffix3607 = some suffix3640 := by decide +kernel

private theorem ok_root_1_0_3_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.r suffix3640 = some suffix3673 := by decide +kernel

private theorem ok_root_1_0_3_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.l suffix3673 = some suffix3706 := by decide +kernel

private theorem ok_root_1_0_3_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.r suffix3706 = some suffix3737 := by decide +kernel

private theorem ok_root_1_0_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.r T2_6.l T3_1.l T4_0.r T5_3.l suffix3336 = some suffix3737 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_1.l T4_0.r T5_3.l suffix3337 = some suffix3737
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3406)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3338)
            · exact ok_root_1_0_3_b18_b0
            · exact ok_root_1_0_3_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
            · exact ok_root_1_0_3_b18_b2
            · exact ok_root_1_0_3_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
            · exact ok_root_1_0_3_b18_b4
            · exact ok_root_1_0_3_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3405)
            · exact ok_root_1_0_3_b18_b6
            · exact ok_root_1_0_3_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
            · exact ok_root_1_0_3_b18_b8
            · exact ok_root_1_0_3_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
            · exact ok_root_1_0_3_b18_b10
            · exact ok_root_1_0_3_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3442)
            · exact ok_root_1_0_3_b18_b12
            · exact ok_root_1_0_3_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3471)
            · exact ok_root_1_0_3_b18_b14
            · exact ok_root_1_0_3_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3476)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
            · exact ok_root_1_0_3_b18_b16
            · exact ok_root_1_0_3_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3475)
            · exact ok_root_1_0_3_b18_b18
            · exact ok_root_1_0_3_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3509)
            · exact ok_root_1_0_3_b18_b20
            · exact ok_root_1_0_3_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3573)
            · exact ok_root_1_0_3_b18_b22
            · exact ok_root_1_0_3_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3604)
            · exact ok_root_1_0_3_b18_b24
            · exact ok_root_1_0_3_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3606)
            · exact ok_root_1_0_3_b18_b26
            · exact ok_root_1_0_3_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3640)
            · exact ok_root_1_0_3_b18_b28
            · exact ok_root_1_0_3_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3706)
            · exact ok_root_1_0_3_b18_b30
            · exact ok_root_1_0_3_b18_b31

private theorem ok_root_1_0_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.r T2_6.l T3_1.l T4_0.r T5_3.r suffix3737 = some suffix3867 := by decide +kernel

private theorem ok_root_1_0_3_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.l suffix3868 = some suffix3901 := by decide +kernel

private theorem ok_root_1_0_3_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.r suffix3901 = some suffix3934 := by decide +kernel

private theorem ok_root_1_0_3_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.l suffix3934 = some suffix3967 := by decide +kernel

private theorem ok_root_1_0_3_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.r suffix3967 = some suffix4000 := by decide +kernel

private theorem ok_root_1_0_3_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.l suffix4000 = some suffix4028 := by decide +kernel

private theorem ok_root_1_0_3_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.r suffix4028 = some suffix4055 := by decide +kernel

private theorem ok_root_1_0_3_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.l suffix4055 = some suffix4088 := by decide +kernel

private theorem ok_root_1_0_3_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.r suffix4088 = some suffix4121 := by decide +kernel

private theorem ok_root_1_0_3_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.l suffix4121 = some suffix4154 := by decide +kernel

private theorem ok_root_1_0_3_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.r suffix4154 = some suffix4180 := by decide +kernel

private theorem ok_root_1_0_3_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.l suffix4180 = some suffix4213 := by decide +kernel

private theorem ok_root_1_0_3_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.r suffix4213 = some suffix4246 := by decide +kernel

private theorem ok_root_1_0_3_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.l suffix4246 = some suffix4265 := by decide +kernel

private theorem ok_root_1_0_3_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.r suffix4265 = some suffix4273 := by decide +kernel

private theorem ok_root_1_0_3_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.l suffix4273 = some suffix4306 := by decide +kernel

private theorem ok_root_1_0_3_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.r suffix4306 = some suffix4336 := by decide +kernel

private theorem ok_root_1_0_3_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.l suffix4336 = some suffix4369 := by decide +kernel

private theorem ok_root_1_0_3_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.r suffix4369 = some suffix4402 := by decide +kernel

private theorem ok_root_1_0_3_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.l suffix4402 = some suffix4435 := by decide +kernel

private theorem ok_root_1_0_3_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.r suffix4435 = some suffix4468 := by decide +kernel

private theorem ok_root_1_0_3_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.l suffix4468 = some suffix4469 := by decide +kernel

private theorem ok_root_1_0_3_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.r suffix4469 = some suffix4495 := by decide +kernel

private theorem ok_root_1_0_3_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.l suffix4495 = some suffix4528 := by decide +kernel

private theorem ok_root_1_0_3_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.r suffix4528 = some suffix4561 := by decide +kernel

private theorem ok_root_1_0_3_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.l suffix4561 = some suffix4594 := by decide +kernel

private theorem ok_root_1_0_3_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.r suffix4594 = some suffix4623 := by decide +kernel

private theorem ok_root_1_0_3_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.l suffix4623 = some suffix4656 := by decide +kernel

private theorem ok_root_1_0_3_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.r suffix4656 = some suffix4689 := by decide +kernel

private theorem ok_root_1_0_3_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.l suffix4689 = some suffix4710 := by decide +kernel

private theorem ok_root_1_0_3_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.r suffix4710 = some suffix4727 := by decide +kernel

private theorem ok_root_1_0_3_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.l suffix4727 = some suffix4760 := by decide +kernel

private theorem ok_root_1_0_3_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.r suffix4760 = some suffix4793 := by decide +kernel

private theorem ok_root_1_0_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.r T2_6.l T3_1.r T4_0.l T5_3.l suffix3867 = some suffix4793 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_1.r T4_0.l T5_3.l suffix3868 = some suffix4793
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4336)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4121)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3901)
            · exact ok_root_1_0_3_b20_b0
            · exact ok_root_1_0_3_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3967)
            · exact ok_root_1_0_3_b20_b2
            · exact ok_root_1_0_3_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4028)
            · exact ok_root_1_0_3_b20_b4
            · exact ok_root_1_0_3_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4088)
            · exact ok_root_1_0_3_b20_b6
            · exact ok_root_1_0_3_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4154)
            · exact ok_root_1_0_3_b20_b8
            · exact ok_root_1_0_3_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4213)
            · exact ok_root_1_0_3_b20_b10
            · exact ok_root_1_0_3_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
            · exact ok_root_1_0_3_b20_b12
            · exact ok_root_1_0_3_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4306)
            · exact ok_root_1_0_3_b20_b14
            · exact ok_root_1_0_3_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4561)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4369)
            · exact ok_root_1_0_3_b20_b16
            · exact ok_root_1_0_3_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4435)
            · exact ok_root_1_0_3_b20_b18
            · exact ok_root_1_0_3_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4469)
            · exact ok_root_1_0_3_b20_b20
            · exact ok_root_1_0_3_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4528)
            · exact ok_root_1_0_3_b20_b22
            · exact ok_root_1_0_3_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4594)
            · exact ok_root_1_0_3_b20_b24
            · exact ok_root_1_0_3_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4656)
            · exact ok_root_1_0_3_b20_b26
            · exact ok_root_1_0_3_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
            · exact ok_root_1_0_3_b20_b28
            · exact ok_root_1_0_3_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4760)
            · exact ok_root_1_0_3_b20_b30
            · exact ok_root_1_0_3_b20_b31

private theorem ok_root_1_0_3_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.l T5_3.r.l suffix4794 = some suffix4813 := by decide +kernel

private theorem ok_root_1_0_3_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.l T5_3.r.r suffix4813 = some suffix4814 := by decide +kernel

private theorem ok_root_1_0_3_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.r T5_3.r.l suffix4814 = some suffix4839 := by decide +kernel

private theorem ok_root_1_0_3_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.l.r T5_3.r.r suffix4839 = some suffix4840 := by decide +kernel

private theorem ok_root_1_0_3_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.l T5_3.r.l suffix4840 = some suffix4847 := by decide +kernel

private theorem ok_root_1_0_3_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.l T5_3.r.r suffix4847 = some suffix4847 := by decide +kernel

private theorem ok_root_1_0_3_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.r T5_3.r.l suffix4847 = some suffix4868 := by decide +kernel

private theorem ok_root_1_0_3_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.l.r T5_3.r.r suffix4868 = some suffix4869 := by decide +kernel

private theorem ok_root_1_0_3_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.l T5_3.r.l suffix4869 = some suffix4872 := by decide +kernel

private theorem ok_root_1_0_3_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.l T5_3.r.r suffix4872 = some suffix4872 := by decide +kernel

private theorem ok_root_1_0_3_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.r T5_3.r.l suffix4872 = some suffix4893 := by decide +kernel

private theorem ok_root_1_0_3_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.l.r T5_3.r.r suffix4893 = some suffix4894 := by decide +kernel

private theorem ok_root_1_0_3_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.l T5_3.r.l suffix4894 = some suffix4896 := by decide +kernel

private theorem ok_root_1_0_3_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.l T5_3.r.r suffix4896 = some suffix4896 := by decide +kernel

private theorem ok_root_1_0_3_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.r T5_3.r.l suffix4896 = some suffix4911 := by decide +kernel

private theorem ok_root_1_0_3_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.l.r T5_3.r.r suffix4911 = some suffix4912 := by decide +kernel

private theorem ok_root_1_0_3_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.l.l T5_3.r.l suffix4912 = some suffix4937 := by decide +kernel

private theorem ok_root_1_0_3_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.l.l T5_3.r.r suffix4937 = some suffix4938 := by decide +kernel

private theorem ok_root_1_0_3_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.l.r T5_3.r.l suffix4938 = some suffix4971 := by decide +kernel

private theorem ok_root_1_0_3_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.l.r T5_3.r.r suffix4971 = some suffix4989 := by decide +kernel

private theorem ok_root_1_0_3_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.l.l T5_3.r.l suffix4989 = some suffix4990 := by decide +kernel

private theorem ok_root_1_0_3_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.l.l T5_3.r.r suffix4990 = some suffix4991 := by decide +kernel

private theorem ok_root_1_0_3_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.l.r T5_3.r.l suffix4991 = some suffix5024 := by decide +kernel

private theorem ok_root_1_0_3_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.l.r T5_3.r.r suffix5024 = some suffix5025 := by decide +kernel

private theorem ok_root_1_0_3_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.l.l T5_3.r.l suffix5025 = some suffix5038 := by decide +kernel

private theorem ok_root_1_0_3_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.l.l T5_3.r.r suffix5038 = some suffix5038 := by decide +kernel

private theorem ok_root_1_0_3_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.l.r T5_3.r.l suffix5038 = some suffix5071 := by decide +kernel

private theorem ok_root_1_0_3_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.l.r T5_3.r.r suffix5071 = some suffix5080 := by decide +kernel

private theorem ok_root_1_0_3_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.l.l T5_3.r.l suffix5080 = some suffix5081 := by decide +kernel

private theorem ok_root_1_0_3_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.l.l T5_3.r.r suffix5081 = some suffix5081 := by decide +kernel

private theorem ok_root_1_0_3_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.l.r T5_3.r.l suffix5081 = some suffix5113 := by decide +kernel

private theorem ok_root_1_0_3_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.l.r T5_3.r.r suffix5113 = some suffix5114 := by decide +kernel

private theorem ok_root_1_0_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.r T2_6.l T3_1.r T4_0.l T5_3.r suffix4793 = some suffix5114 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_1.r T4_0.l T5_3.r suffix4794 = some suffix5114
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4912)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4869)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4840)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4813)
            · exact ok_root_1_0_3_b21_b0
            · exact ok_root_1_0_3_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4839)
            · exact ok_root_1_0_3_b21_b2
            · exact ok_root_1_0_3_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
            · exact ok_root_1_0_3_b21_b4
            · exact ok_root_1_0_3_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4868)
            · exact ok_root_1_0_3_b21_b6
            · exact ok_root_1_0_3_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4872)
            · exact ok_root_1_0_3_b21_b8
            · exact ok_root_1_0_3_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4893)
            · exact ok_root_1_0_3_b21_b10
            · exact ok_root_1_0_3_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4896)
            · exact ok_root_1_0_3_b21_b12
            · exact ok_root_1_0_3_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
            · exact ok_root_1_0_3_b21_b14
            · exact ok_root_1_0_3_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5025)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4989)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4937)
            · exact ok_root_1_0_3_b21_b16
            · exact ok_root_1_0_3_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4971)
            · exact ok_root_1_0_3_b21_b18
            · exact ok_root_1_0_3_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4990)
            · exact ok_root_1_0_3_b21_b20
            · exact ok_root_1_0_3_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5024)
            · exact ok_root_1_0_3_b21_b22
            · exact ok_root_1_0_3_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5038)
            · exact ok_root_1_0_3_b21_b24
            · exact ok_root_1_0_3_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5071)
            · exact ok_root_1_0_3_b21_b26
            · exact ok_root_1_0_3_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5081)
            · exact ok_root_1_0_3_b21_b28
            · exact ok_root_1_0_3_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5113)
            · exact ok_root_1_0_3_b21_b30
            · exact ok_root_1_0_3_b21_b31

private theorem ok_root_1_0_3_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.r.l T5_3.l.l suffix5115 = some suffix5148 := by decide +kernel

private theorem ok_root_1_0_3_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.r.l T5_3.l.r suffix5148 = some suffix5181 := by decide +kernel

private theorem ok_root_1_0_3_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.r.r T5_3.l.l suffix5181 = some suffix5182 := by decide +kernel

private theorem ok_root_1_0_3_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.r.r T5_3.l.r suffix5182 = some suffix5183 := by decide +kernel

private theorem ok_root_1_0_3_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.r.l T5_3.l.l suffix5183 = some suffix5184 := by decide +kernel

private theorem ok_root_1_0_3_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.r.l T5_3.l.r suffix5184 = some suffix5212 := by decide +kernel

private theorem ok_root_1_0_3_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.r.r T5_3.l.l suffix5212 = some suffix5213 := by decide +kernel

private theorem ok_root_1_0_3_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.r.r T5_3.l.r suffix5213 = some suffix5214 := by decide +kernel

private theorem ok_root_1_0_3_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.r.l T5_3.l.l suffix5214 = some suffix5247 := by decide +kernel

private theorem ok_root_1_0_3_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.r.l T5_3.l.r suffix5247 = some suffix5280 := by decide +kernel

private theorem ok_root_1_0_3_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.r.r T5_3.l.l suffix5280 = some suffix5281 := by decide +kernel

private theorem ok_root_1_0_3_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.r.r T5_3.l.r suffix5281 = some suffix5282 := by decide +kernel

private theorem ok_root_1_0_3_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.r.l T5_3.l.l suffix5282 = some suffix5283 := by decide +kernel

private theorem ok_root_1_0_3_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.r.l T5_3.l.r suffix5283 = some suffix5313 := by decide +kernel

private theorem ok_root_1_0_3_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.r.r T5_3.l.l suffix5313 = some suffix5314 := by decide +kernel

private theorem ok_root_1_0_3_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.r.r T5_3.l.r suffix5314 = some suffix5315 := by decide +kernel

private theorem ok_root_1_0_3_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.r.l T5_3.l.l suffix5315 = some suffix5348 := by decide +kernel

private theorem ok_root_1_0_3_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.r.l T5_3.l.r suffix5348 = some suffix5381 := by decide +kernel

private theorem ok_root_1_0_3_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.r.r T5_3.l.l suffix5381 = some suffix5413 := by decide +kernel

private theorem ok_root_1_0_3_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.r.r T5_3.l.r suffix5413 = some suffix5446 := by decide +kernel

private theorem ok_root_1_0_3_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.r.l T5_3.l.l suffix5446 = some suffix5479 := by decide +kernel

private theorem ok_root_1_0_3_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.r.l T5_3.l.r suffix5479 = some suffix5512 := by decide +kernel

private theorem ok_root_1_0_3_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.r.r T5_3.l.l suffix5512 = some suffix5513 := by decide +kernel

private theorem ok_root_1_0_3_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.r.r T5_3.l.r suffix5513 = some suffix5514 := by decide +kernel

private theorem ok_root_1_0_3_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.r.l T5_3.l.l suffix5514 = some suffix5547 := by decide +kernel

private theorem ok_root_1_0_3_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.r.l T5_3.l.r suffix5547 = some suffix5580 := by decide +kernel

private theorem ok_root_1_0_3_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.r.r T5_3.l.l suffix5580 = some suffix5613 := by decide +kernel

private theorem ok_root_1_0_3_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.r.r T5_3.l.r suffix5613 = some suffix5646 := by decide +kernel

private theorem ok_root_1_0_3_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.r.l T5_3.l.l suffix5646 = some suffix5679 := by decide +kernel

private theorem ok_root_1_0_3_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.r.l T5_3.l.r suffix5679 = some suffix5712 := by decide +kernel

private theorem ok_root_1_0_3_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.r.r T5_3.l.l suffix5712 = some suffix5713 := by decide +kernel

private theorem ok_root_1_0_3_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.r.r T5_3.l.r suffix5713 = some suffix5714 := by decide +kernel

private theorem ok_root_1_0_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.r T2_6.l T3_1.r T4_0.r T5_3.l suffix5114 = some suffix5714 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_1.r T4_0.r T5_3.l suffix5115 = some suffix5714
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5214)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5148)
            · exact ok_root_1_0_3_b22_b0
            · exact ok_root_1_0_3_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5182)
            · exact ok_root_1_0_3_b22_b2
            · exact ok_root_1_0_3_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5184)
            · exact ok_root_1_0_3_b22_b4
            · exact ok_root_1_0_3_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5213)
            · exact ok_root_1_0_3_b22_b6
            · exact ok_root_1_0_3_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5282)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5247)
            · exact ok_root_1_0_3_b22_b8
            · exact ok_root_1_0_3_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5281)
            · exact ok_root_1_0_3_b22_b10
            · exact ok_root_1_0_3_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5283)
            · exact ok_root_1_0_3_b22_b12
            · exact ok_root_1_0_3_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
            · exact ok_root_1_0_3_b22_b14
            · exact ok_root_1_0_3_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5514)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5446)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5381)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
            · exact ok_root_1_0_3_b22_b16
            · exact ok_root_1_0_3_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5413)
            · exact ok_root_1_0_3_b22_b18
            · exact ok_root_1_0_3_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5479)
            · exact ok_root_1_0_3_b22_b20
            · exact ok_root_1_0_3_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5513)
            · exact ok_root_1_0_3_b22_b22
            · exact ok_root_1_0_3_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5547)
            · exact ok_root_1_0_3_b22_b24
            · exact ok_root_1_0_3_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5613)
            · exact ok_root_1_0_3_b22_b26
            · exact ok_root_1_0_3_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5679)
            · exact ok_root_1_0_3_b22_b28
            · exact ok_root_1_0_3_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5713)
            · exact ok_root_1_0_3_b22_b30
            · exact ok_root_1_0_3_b22_b31

private theorem ok_root_1_0_3_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.r.l T5_3.r.l suffix5715 = some suffix5735 := by decide +kernel

private theorem ok_root_1_0_3_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.r.l T5_3.r.r suffix5735 = some suffix5736 := by decide +kernel

private theorem ok_root_1_0_3_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.r.r T5_3.r.l suffix5736 = some suffix5737 := by decide +kernel

private theorem ok_root_1_0_3_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.l T4_0.r.r T5_3.r.r suffix5737 = some suffix5737 := by decide +kernel

private theorem ok_root_1_0_3_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.r.l T5_3.r.l suffix5737 = some suffix5738 := by decide +kernel

private theorem ok_root_1_0_3_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.r.l T5_3.r.r suffix5738 = some suffix5739 := by decide +kernel

private theorem ok_root_1_0_3_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.r.r T5_3.r.l suffix5739 = some suffix5740 := by decide +kernel

private theorem ok_root_1_0_3_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.l T3_1.r.r T4_0.r.r T5_3.r.r suffix5740 = some suffix5740 := by decide +kernel

private theorem ok_root_1_0_3_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.r.l T5_3.r.l suffix5740 = some suffix5759 := by decide +kernel

private theorem ok_root_1_0_3_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.r.l T5_3.r.r suffix5759 = some suffix5760 := by decide +kernel

private theorem ok_root_1_0_3_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.r.r T5_3.r.l suffix5760 = some suffix5761 := by decide +kernel

private theorem ok_root_1_0_3_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.l T4_0.r.r T5_3.r.r suffix5761 = some suffix5761 := by decide +kernel

private theorem ok_root_1_0_3_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.r.l T5_3.r.l suffix5761 = some suffix5762 := by decide +kernel

private theorem ok_root_1_0_3_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.r.l T5_3.r.r suffix5762 = some suffix5763 := by decide +kernel

private theorem ok_root_1_0_3_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.r.r T5_3.r.l suffix5763 = some suffix5764 := by decide +kernel

private theorem ok_root_1_0_3_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_4.r.l T2_6.l.r T3_1.r.r T4_0.r.r T5_3.r.r suffix5764 = some suffix5764 := by decide +kernel

private theorem ok_root_1_0_3_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.r.l T5_3.r.l suffix5764 = some suffix5797 := by decide +kernel

private theorem ok_root_1_0_3_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.r.l T5_3.r.r suffix5797 = some suffix5818 := by decide +kernel

private theorem ok_root_1_0_3_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.r.r T5_3.r.l suffix5818 = some suffix5845 := by decide +kernel

private theorem ok_root_1_0_3_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.l T3_1.r.l T4_0.r.r T5_3.r.r suffix5845 = some suffix5851 := by decide +kernel

private theorem ok_root_1_0_3_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.r.l T5_3.r.l suffix5851 = some suffix5883 := by decide +kernel

private theorem ok_root_1_0_3_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.r.l T5_3.r.r suffix5883 = some suffix5896 := by decide +kernel

private theorem ok_root_1_0_3_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.r.r T5_3.r.l suffix5896 = some suffix5897 := by decide +kernel

private theorem ok_root_1_0_3_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.l T3_1.r.r T4_0.r.r T5_3.r.r suffix5897 = some suffix5898 := by decide +kernel

private theorem ok_root_1_0_3_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.r.l T5_3.r.l suffix5898 = some suffix5931 := by decide +kernel

private theorem ok_root_1_0_3_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.r.l T5_3.r.r suffix5931 = some suffix5948 := by decide +kernel

private theorem ok_root_1_0_3_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.r.r T5_3.r.l suffix5948 = some suffix5979 := by decide +kernel

private theorem ok_root_1_0_3_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.r T3_1.r.l T4_0.r.r T5_3.r.r suffix5979 = some suffix5986 := by decide +kernel

private theorem ok_root_1_0_3_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.r.l T5_3.r.l suffix5986 = some suffix6019 := by decide +kernel

private theorem ok_root_1_0_3_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.r.l T5_3.r.r suffix6019 = some suffix6038 := by decide +kernel

private theorem ok_root_1_0_3_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.r.r T5_3.r.l suffix6038 = some suffix6039 := by decide +kernel

private theorem ok_root_1_0_3_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_4.r.r T2_6.l.r T3_1.r.r T4_0.r.r T5_3.r.r suffix6039 = some suffix6040 := by decide +kernel

private theorem ok_root_1_0_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.r T2_6.l T3_1.r T4_0.r T5_3.r suffix5714 = some suffix6040 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_1.r T4_0.r T5_3.r suffix5715 = some suffix6040
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5764)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5740)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5735)
            · exact ok_root_1_0_3_b23_b0
            · exact ok_root_1_0_3_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5737)
            · exact ok_root_1_0_3_b23_b2
            · exact ok_root_1_0_3_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5738)
            · exact ok_root_1_0_3_b23_b4
            · exact ok_root_1_0_3_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5740)
            · exact ok_root_1_0_3_b23_b6
            · exact ok_root_1_0_3_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5759)
            · exact ok_root_1_0_3_b23_b8
            · exact ok_root_1_0_3_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5761)
            · exact ok_root_1_0_3_b23_b10
            · exact ok_root_1_0_3_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5762)
            · exact ok_root_1_0_3_b23_b12
            · exact ok_root_1_0_3_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5764)
            · exact ok_root_1_0_3_b23_b14
            · exact ok_root_1_0_3_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5898)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5797)
            · exact ok_root_1_0_3_b23_b16
            · exact ok_root_1_0_3_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5845)
            · exact ok_root_1_0_3_b23_b18
            · exact ok_root_1_0_3_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5883)
            · exact ok_root_1_0_3_b23_b20
            · exact ok_root_1_0_3_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5897)
            · exact ok_root_1_0_3_b23_b22
            · exact ok_root_1_0_3_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5986)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5931)
            · exact ok_root_1_0_3_b23_b24
            · exact ok_root_1_0_3_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
            · exact ok_root_1_0_3_b23_b26
            · exact ok_root_1_0_3_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6019)
            · exact ok_root_1_0_3_b23_b28
            · exact ok_root_1_0_3_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6039)
            · exact ok_root_1_0_3_b23_b30
            · exact ok_root_1_0_3_b23_b31

private theorem ok_root_1_0_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.r T2_6.r T3_1.l T4_0.l T5_3.l suffix6040 = some suffix6159 := by decide +kernel

private theorem ok_root_1_0_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.r T2_6.r T3_1.l T4_0.l T5_3.r suffix6159 = some suffix6168 := by decide +kernel

private theorem ok_root_1_0_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.r T2_6.r T3_1.l T4_0.r T5_3.l suffix6168 = some suffix6304 := by decide +kernel

private theorem ok_root_1_0_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.r T2_6.r T3_1.l T4_0.r T5_3.r suffix6304 = some suffix6319 := by decide +kernel

private theorem ok_root_1_0_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.r T2_6.r T3_1.r T4_0.l T5_3.l suffix6319 = some suffix6556 := by decide +kernel

private theorem ok_root_1_0_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.r T2_6.r T3_1.r T4_0.l T5_3.r suffix6556 = some suffix6591 := by decide +kernel

private theorem ok_root_1_0_3_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.l suffix6592 = some suffix6621 := by decide +kernel

private theorem ok_root_1_0_3_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.r suffix6621 = some suffix6644 := by decide +kernel

private theorem ok_root_1_0_3_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.l suffix6644 = some suffix6645 := by decide +kernel

private theorem ok_root_1_0_3_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.r suffix6645 = some suffix6646 := by decide +kernel

private theorem ok_root_1_0_3_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.r.l T3_1.r.r T4_0.r.l T5_3.l.l suffix6646 = some suffix6647 := by decide +kernel

private theorem ok_root_1_0_3_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.r.l T3_1.r.r T4_0.r.l T5_3.l.r suffix6647 = some suffix6648 := by decide +kernel

private theorem ok_root_1_0_3_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.r.l T3_1.r.r T4_0.r.r T5_3.l.l suffix6648 = some suffix6649 := by decide +kernel

private theorem ok_root_1_0_3_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.r.l T3_1.r.r T4_0.r.r T5_3.l.r suffix6649 = some suffix6650 := by decide +kernel

private theorem ok_root_1_0_3_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.r.r T3_1.r.l T4_0.r.l T5_3.l.l suffix6650 = some suffix6651 := by decide +kernel

private theorem ok_root_1_0_3_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.r.r T3_1.r.l T4_0.r.l T5_3.l.r suffix6651 = some suffix6652 := by decide +kernel

private theorem ok_root_1_0_3_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.r.r T3_1.r.l T4_0.r.r T5_3.l.l suffix6652 = some suffix6653 := by decide +kernel

private theorem ok_root_1_0_3_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.r.r T3_1.r.l T4_0.r.r T5_3.l.r suffix6653 = some suffix6654 := by decide +kernel

private theorem ok_root_1_0_3_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.l T2_6.r.r T3_1.r.r T4_0.r.l T5_3.l.l suffix6654 = some suffix6655 := by decide +kernel

private theorem ok_root_1_0_3_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.l T2_6.r.r T3_1.r.r T4_0.r.l T5_3.l.r suffix6655 = some suffix6656 := by decide +kernel

private theorem ok_root_1_0_3_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.l T2_6.r.r T3_1.r.r T4_0.r.r T5_3.l.l suffix6656 = some suffix6656 := by decide +kernel

private theorem ok_root_1_0_3_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.l T2_6.r.r T3_1.r.r T4_0.r.r T5_3.l.r suffix6656 = some suffix6657 := by decide +kernel

private theorem ok_root_1_0_3_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.l suffix6657 = some suffix6690 := by decide +kernel

private theorem ok_root_1_0_3_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.r suffix6690 = some suffix6723 := by decide +kernel

private theorem ok_root_1_0_3_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.l suffix6723 = some suffix6750 := by decide +kernel

private theorem ok_root_1_0_3_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.r suffix6750 = some suffix6783 := by decide +kernel

private theorem ok_root_1_0_3_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.r.l T3_1.r.r T4_0.r.l T5_3.l.l suffix6783 = some suffix6815 := by decide +kernel

private theorem ok_root_1_0_3_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.r.l T3_1.r.r T4_0.r.l T5_3.l.r suffix6815 = some suffix6848 := by decide +kernel

private theorem ok_root_1_0_3_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.r.l T3_1.r.r T4_0.r.r T5_3.l.l suffix6848 = some suffix6849 := by decide +kernel

private theorem ok_root_1_0_3_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.r.l T3_1.r.r T4_0.r.r T5_3.l.r suffix6849 = some suffix6850 := by decide +kernel

private theorem ok_root_1_0_3_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.r.r T3_1.r.l T4_0.r.l T5_3.l.l suffix6850 = some suffix6874 := by decide +kernel

private theorem ok_root_1_0_3_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.r.r T3_1.r.l T4_0.r.l T5_3.l.r suffix6874 = some suffix6895 := by decide +kernel

private theorem ok_root_1_0_3_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.r.r T3_1.r.l T4_0.r.r T5_3.l.l suffix6895 = some suffix6896 := by decide +kernel

private theorem ok_root_1_0_3_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.r.r T3_1.r.l T4_0.r.r T5_3.l.r suffix6896 = some suffix6897 := by decide +kernel

private theorem ok_root_1_0_3_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_4.r.r T2_6.r.r T3_1.r.r T4_0.r.l T5_3.l.l suffix6897 = some suffix6898 := by decide +kernel

private theorem ok_root_1_0_3_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_4.r.r T2_6.r.r T3_1.r.r T4_0.r.l T5_3.l.r suffix6898 = some suffix6899 := by decide +kernel

private theorem ok_root_1_0_3_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_4.r.r T2_6.r.r T3_1.r.r T4_0.r.r T5_3.l.l suffix6899 = some suffix6900 := by decide +kernel

private theorem ok_root_1_0_3_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_4.r.r T2_6.r.r T3_1.r.r T4_0.r.r T5_3.l.r suffix6900 = some suffix6901 := by decide +kernel

private theorem ok_root_1_0_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.r T2_6.r T3_1.r T4_0.r T5_3.l suffix6591 = some suffix6901 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.r T3_1.r T4_0.r T5_3.l suffix6592 = some suffix6901
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6657)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6650)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6646)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6621)
            · exact ok_root_1_0_3_b30_b0
            · exact ok_root_1_0_3_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6645)
            · exact ok_root_1_0_3_b30_b2
            · exact ok_root_1_0_3_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6647)
            · exact ok_root_1_0_3_b30_b4
            · exact ok_root_1_0_3_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6649)
            · exact ok_root_1_0_3_b30_b6
            · exact ok_root_1_0_3_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6654)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6651)
            · exact ok_root_1_0_3_b30_b8
            · exact ok_root_1_0_3_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6653)
            · exact ok_root_1_0_3_b30_b10
            · exact ok_root_1_0_3_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6655)
            · exact ok_root_1_0_3_b30_b12
            · exact ok_root_1_0_3_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6656)
            · exact ok_root_1_0_3_b30_b14
            · exact ok_root_1_0_3_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6850)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6783)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
            · exact ok_root_1_0_3_b30_b16
            · exact ok_root_1_0_3_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6750)
            · exact ok_root_1_0_3_b30_b18
            · exact ok_root_1_0_3_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6815)
            · exact ok_root_1_0_3_b30_b20
            · exact ok_root_1_0_3_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6849)
            · exact ok_root_1_0_3_b30_b22
            · exact ok_root_1_0_3_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6874)
            · exact ok_root_1_0_3_b30_b24
            · exact ok_root_1_0_3_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6896)
            · exact ok_root_1_0_3_b30_b26
            · exact ok_root_1_0_3_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6898)
            · exact ok_root_1_0_3_b30_b28
            · exact ok_root_1_0_3_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6900)
            · exact ok_root_1_0_3_b30_b30
            · exact ok_root_1_0_3_b30_b31

private theorem ok_root_1_0_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.r T2_6.r T3_1.r T4_0.r T5_3.r suffix6901 = some suffix7000 := by decide +kernel

private theorem ok_root_1_0_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_1.v).add T4_0.v).add T5_3.v) T1_4 T2_6 T3_1 T4_0 T5_3 suffix2281 = some suffix7000 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_6 T3_1 T4_0 T5_3 suffix2282 = some suffix7000
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2675)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_1_0_3_b0
            · exact ok_root_1_0_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2424)
            · exact ok_root_1_0_3_b2
            · exact ok_root_1_0_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
            · exact ok_root_1_0_3_b4
            · exact ok_root_1_0_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2674)
            · exact ok_root_1_0_3_b6
            · exact ok_root_1_0_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
            · exact ok_root_1_0_3_b8
            · exact ok_root_1_0_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2679)
            · exact ok_root_1_0_3_b10
            · exact ok_root_1_0_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2685)
            · exact ok_root_1_0_3_b12
            · exact ok_root_1_0_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
            · exact ok_root_1_0_3_b14
            · exact ok_root_1_0_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6040)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3207)
            · exact ok_root_1_0_3_b16
            · exact ok_root_1_0_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3737)
            · exact ok_root_1_0_3_b18
            · exact ok_root_1_0_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4793)
            · exact ok_root_1_0_3_b20
            · exact ok_root_1_0_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5714)
            · exact ok_root_1_0_3_b22
            · exact ok_root_1_0_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6159)
            · exact ok_root_1_0_3_b24
            · exact ok_root_1_0_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6304)
            · exact ok_root_1_0_3_b26
            · exact ok_root_1_0_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6556)
            · exact ok_root_1_0_3_b28
            · exact ok_root_1_0_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6901)
            · exact ok_root_1_0_3_b30
            · exact ok_root_1_0_3_b31

private theorem ok_root_1_0_4 : run_root_1_0 T5_4 suffix7000 = some suffix7009 := by decide +kernel

private theorem ok_root_1_0_5 : run_root_1_0 T5_5 suffix7009 = some suffix7009 := by decide +kernel

private theorem ok_root_1_0_6 : run_root_1_0 T5_6 suffix7009 = some suffix7009 := by decide +kernel

private theorem ok_root_1_0_7 : run_root_1_0 T5_7 suffix7009 = some suffix7009 := by decide +kernel

private theorem ok_root_1_0_8 : run_root_1_0 T5_8 suffix7009 = some suffix7009 := by decide +kernel

private theorem ok_root_1_0_9 : run_root_1_0 T5_9 suffix7009 = some suffix7009 := by decide +kernel

private theorem ok_root_1_0_10 : run_root_1_0 T5_10 suffix7009 = some suffix7009 := by decide +kernel

private theorem ok_root_1_0_11 : run_root_1_0 T5_11 suffix7009 = some suffix7009 := by decide +kernel

private theorem ok_root_1_0 : run_root_1 T4_0 suffix46 = some suffix7009 := by
  have h12 : allH [] run_root_1_0 suffix7009 = some suffix7009 := rfl
  have h11 := prepend (f := run_root_1_0) ok_root_1_0_11 h12
  have h10 := prepend (f := run_root_1_0) ok_root_1_0_10 h11
  have h9 := prepend (f := run_root_1_0) ok_root_1_0_9 h10
  have h8 := prepend (f := run_root_1_0) ok_root_1_0_8 h9
  have h7 := prepend (f := run_root_1_0) ok_root_1_0_7 h8
  have h6 := prepend (f := run_root_1_0) ok_root_1_0_6 h7
  have h5 := prepend (f := run_root_1_0) ok_root_1_0_5 h6
  have h4 := prepend (f := run_root_1_0) ok_root_1_0_4 h5
  have h3 := prepend (f := run_root_1_0) ok_root_1_0_3 h4
  have h2 := prepend (f := run_root_1_0) ok_root_1_0_2 h3
  have h1 := prepend (f := run_root_1_0) ok_root_1_0_1 h2
  have h0 := prepend (f := run_root_1_0) ok_root_1_0_0 h1
  exact h0

private theorem ok_root_1_1 : run_root_1 T4_1 suffix7009 = some suffix7060 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix7060 = some suffix7062 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix7062 = some suffix7063 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix7063 = some suffix7065 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix7065 = some suffix7068 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix7068 = some suffix7069 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix7069 = some suffix7069 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix7069 = some suffix7069 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix7069 = some suffix7071 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix7071 = some suffix7076 := by decide +kernel

private noncomputable def run_root_1_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_1.v).add T4_11.v).add v.v) T1_4 T2_6 T3_1 T4_11 v

private theorem ok_root_1_11_0 : run_root_1_11 T5_0 suffix7076 = some suffix7077 := by decide +kernel

private theorem ok_root_1_11_1 : run_root_1_11 T5_1 suffix7077 = some suffix7081 := by decide +kernel

private theorem ok_root_1_11_2 : run_root_1_11 T5_2 suffix7081 = some suffix7262 := by decide +kernel

private theorem ok_root_1_11_3 : run_root_1_11 T5_3 suffix7262 = some suffix7364 := by decide +kernel

private theorem ok_root_1_11_4 : run_root_1_11 T5_4 suffix7364 = some suffix7365 := by decide +kernel

private theorem ok_root_1_11_5 : run_root_1_11 T5_5 suffix7365 = some suffix7365 := by decide +kernel

private theorem ok_root_1_11_6 : run_root_1_11 T5_6 suffix7365 = some suffix7365 := by decide +kernel

private theorem ok_root_1_11_7 : run_root_1_11 T5_7 suffix7365 = some suffix7365 := by decide +kernel

private theorem ok_root_1_11_8 : run_root_1_11 T5_8 suffix7365 = some suffix7365 := by decide +kernel

private theorem ok_root_1_11_9 : run_root_1_11 T5_9 suffix7365 = some suffix7365 := by decide +kernel

private theorem ok_root_1_11_10 : run_root_1_11 T5_10 suffix7365 = some suffix7365 := by decide +kernel

private theorem ok_root_1_11_11 : run_root_1_11 T5_11 suffix7365 = some suffix7365 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix7076 = some suffix7365 := by
  have h12 : allH [] run_root_1_11 suffix7365 = some suffix7365 := rfl
  have h11 := prepend (f := run_root_1_11) ok_root_1_11_11 h12
  have h10 := prepend (f := run_root_1_11) ok_root_1_11_10 h11
  have h9 := prepend (f := run_root_1_11) ok_root_1_11_9 h10
  have h8 := prepend (f := run_root_1_11) ok_root_1_11_8 h9
  have h7 := prepend (f := run_root_1_11) ok_root_1_11_7 h8
  have h6 := prepend (f := run_root_1_11) ok_root_1_11_6 h7
  have h5 := prepend (f := run_root_1_11) ok_root_1_11_5 h6
  have h4 := prepend (f := run_root_1_11) ok_root_1_11_4 h5
  have h3 := prepend (f := run_root_1_11) ok_root_1_11_3 h4
  have h2 := prepend (f := run_root_1_11) ok_root_1_11_2 h3
  have h1 := prepend (f := run_root_1_11) ok_root_1_11_1 h2
  have h0 := prepend (f := run_root_1_11) ok_root_1_11_0 h1
  exact h0

private theorem ok_root_1 : run_root T3_1 suffix46 = some suffix7365 := by
  have h12 : allH [] run_root_1 suffix7365 = some suffix7365 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_6.v).add T3_2.v).add v.v) T1_4 T2_6 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix7365 = some suffix7476 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix7476 = some suffix7483 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix7483 = some suffix7483 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix7483 = some suffix7483 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix7483 = some suffix7484 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix7484 = some suffix7523 := by decide +kernel

private noncomputable def run_root_2_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_2.v).add T4_6.v).add v.v) T1_4 T2_6 T3_2 T4_6 v

private theorem ok_root_2_6_0 : run_root_2_6 T5_0 suffix7523 = some suffix7528 := by decide +kernel

private theorem ok_root_2_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.l T3_2.l T4_6.l T5_1.l suffix7529 = some suffix7532 := by decide +kernel

private theorem ok_root_2_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.l T3_2.l T4_6.l T5_1.r suffix7532 = some suffix7533 := by decide +kernel

private theorem ok_root_2_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.l T3_2.l T4_6.r T5_1.l suffix7533 = some suffix7533 := by decide +kernel

private theorem ok_root_2_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.l T3_2.l T4_6.r T5_1.r suffix7533 = some suffix7533 := by decide +kernel

private theorem ok_root_2_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.l T3_2.r T4_6.l T5_1.l suffix7533 = some suffix7548 := by decide +kernel

private theorem ok_root_2_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.l T3_2.r T4_6.l T5_1.r suffix7548 = some suffix7562 := by decide +kernel

private theorem ok_root_2_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.l T3_2.r T4_6.r T5_1.l suffix7562 = some suffix7563 := by decide +kernel

private theorem ok_root_2_6_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.l T3_2.r T4_6.r T5_1.r suffix7563 = some suffix7565 := by decide +kernel

private theorem ok_root_2_6_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.r T3_2.l T4_6.l T5_1.l suffix7565 = some suffix7565 := by decide +kernel

private theorem ok_root_2_6_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.r T3_2.l T4_6.l T5_1.r suffix7565 = some suffix7565 := by decide +kernel

private theorem ok_root_2_6_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.r T3_2.l T4_6.r T5_1.l suffix7565 = some suffix7565 := by decide +kernel

private theorem ok_root_2_6_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.r T3_2.l T4_6.r T5_1.r suffix7565 = some suffix7565 := by decide +kernel

private theorem ok_root_2_6_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.r T3_2.r T4_6.l T5_1.l suffix7565 = some suffix7565 := by decide +kernel

private theorem ok_root_2_6_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.r T3_2.r T4_6.l T5_1.r suffix7565 = some suffix7565 := by decide +kernel

private theorem ok_root_2_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.r T3_2.r T4_6.r T5_1.l suffix7565 = some suffix7565 := by decide +kernel

private theorem ok_root_2_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.r T3_2.r T4_6.r T5_1.r suffix7565 = some suffix7565 := by decide +kernel

private theorem ok_root_2_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.l T3_2.l T4_6.l T5_1.l suffix7565 = some suffix7569 := by decide +kernel

private theorem ok_root_2_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.l T3_2.l T4_6.l T5_1.r suffix7569 = some suffix7570 := by decide +kernel

private theorem ok_root_2_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.l T3_2.l T4_6.r T5_1.l suffix7570 = some suffix7571 := by decide +kernel

private theorem ok_root_2_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.l T3_2.l T4_6.r T5_1.r suffix7571 = some suffix7571 := by decide +kernel

private theorem ok_root_2_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.l T3_2.r T4_6.l T5_1.l suffix7571 = some suffix7737 := by decide +kernel

private theorem ok_root_2_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.l T3_2.r T4_6.l T5_1.r suffix7737 = some suffix7888 := by decide +kernel

private theorem ok_root_2_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.l T3_2.r T4_6.r T5_1.l suffix7888 = some suffix7924 := by decide +kernel

private theorem ok_root_2_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.l T3_2.r T4_6.r T5_1.r suffix7924 = some suffix7969 := by decide +kernel

private theorem ok_root_2_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.r T3_2.l T4_6.l T5_1.l suffix7969 = some suffix7969 := by decide +kernel

private theorem ok_root_2_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.r T3_2.l T4_6.l T5_1.r suffix7969 = some suffix7969 := by decide +kernel

private theorem ok_root_2_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.r T3_2.l T4_6.r T5_1.l suffix7969 = some suffix7969 := by decide +kernel

private theorem ok_root_2_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.r T3_2.l T4_6.r T5_1.r suffix7969 = some suffix7969 := by decide +kernel

private theorem ok_root_2_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.r T3_2.r T4_6.l T5_1.l suffix7969 = some suffix7969 := by decide +kernel

private theorem ok_root_2_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.r T3_2.r T4_6.l T5_1.r suffix7969 = some suffix7970 := by decide +kernel

private theorem ok_root_2_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.r T3_2.r T4_6.r T5_1.l suffix7970 = some suffix7970 := by decide +kernel

private theorem ok_root_2_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.r T3_2.r T4_6.r T5_1.r suffix7970 = some suffix7970 := by decide +kernel

private theorem ok_root_2_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_2.v).add T4_6.v).add T5_1.v) T1_4 T2_6 T3_2 T4_6 T5_1 suffix7528 = some suffix7970 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_6 T3_2 T4_6 T5_1 suffix7529 = some suffix7970
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
            · exact ok_root_2_6_1_b0
            · exact ok_root_2_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
            · exact ok_root_2_6_1_b2
            · exact ok_root_2_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7548)
            · exact ok_root_2_6_1_b4
            · exact ok_root_2_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
            · exact ok_root_2_6_1_b6
            · exact ok_root_2_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
            · exact ok_root_2_6_1_b8
            · exact ok_root_2_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
            · exact ok_root_2_6_1_b10
            · exact ok_root_2_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
            · exact ok_root_2_6_1_b12
            · exact ok_root_2_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
            · exact ok_root_2_6_1_b14
            · exact ok_root_2_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7569)
            · exact ok_root_2_6_1_b16
            · exact ok_root_2_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
            · exact ok_root_2_6_1_b18
            · exact ok_root_2_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7737)
            · exact ok_root_2_6_1_b20
            · exact ok_root_2_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7924)
            · exact ok_root_2_6_1_b22
            · exact ok_root_2_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
            · exact ok_root_2_6_1_b24
            · exact ok_root_2_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
            · exact ok_root_2_6_1_b26
            · exact ok_root_2_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
            · exact ok_root_2_6_1_b28
            · exact ok_root_2_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
            · exact ok_root_2_6_1_b30
            · exact ok_root_2_6_1_b31

private theorem ok_root_2_6_2 : run_root_2_6 T5_2 suffix7970 = some suffix7974 := by decide +kernel

private theorem ok_root_2_6_3 : run_root_2_6 T5_3 suffix7974 = some suffix7974 := by decide +kernel

private theorem ok_root_2_6_4 : run_root_2_6 T5_4 suffix7974 = some suffix7974 := by decide +kernel

private theorem ok_root_2_6_5 : run_root_2_6 T5_5 suffix7974 = some suffix7974 := by decide +kernel

private theorem ok_root_2_6_6 : run_root_2_6 T5_6 suffix7974 = some suffix7974 := by decide +kernel

private theorem ok_root_2_6_7 : run_root_2_6 T5_7 suffix7974 = some suffix7974 := by decide +kernel

private theorem ok_root_2_6_8 : run_root_2_6 T5_8 suffix7974 = some suffix7974 := by decide +kernel

private theorem ok_root_2_6_9 : run_root_2_6 T5_9 suffix7974 = some suffix7974 := by decide +kernel

private theorem ok_root_2_6_10 : run_root_2_6 T5_10 suffix7974 = some suffix7974 := by decide +kernel

private theorem ok_root_2_6_11 : run_root_2_6 T5_11 suffix7974 = some suffix7974 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix7523 = some suffix7974 := by
  have h12 : allH [] run_root_2_6 suffix7974 = some suffix7974 := rfl
  have h11 := prepend (f := run_root_2_6) ok_root_2_6_11 h12
  have h10 := prepend (f := run_root_2_6) ok_root_2_6_10 h11
  have h9 := prepend (f := run_root_2_6) ok_root_2_6_9 h10
  have h8 := prepend (f := run_root_2_6) ok_root_2_6_8 h9
  have h7 := prepend (f := run_root_2_6) ok_root_2_6_7 h8
  have h6 := prepend (f := run_root_2_6) ok_root_2_6_6 h7
  have h5 := prepend (f := run_root_2_6) ok_root_2_6_5 h6
  have h4 := prepend (f := run_root_2_6) ok_root_2_6_4 h5
  have h3 := prepend (f := run_root_2_6) ok_root_2_6_3 h4
  have h2 := prepend (f := run_root_2_6) ok_root_2_6_2 h3
  have h1 := prepend (f := run_root_2_6) ok_root_2_6_1 h2
  have h0 := prepend (f := run_root_2_6) ok_root_2_6_0 h1
  exact h0

private theorem ok_root_2_7 : run_root_2 T4_7 suffix7974 = some suffix7976 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix7976 = some suffix7977 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix7977 = some suffix7978 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix7978 = some suffix7978 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix7978 = some suffix7987 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix7365 = some suffix7987 := by
  have h12 : allH [] run_root_2 suffix7987 = some suffix7987 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_6.v).add T3_3.v).add v.v) T1_4 T2_6 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix7987 = some suffix7990 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix7990 = some suffix7991 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix7991 = some suffix7991 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix7991 = some suffix7991 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix7991 = some suffix7991 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix7991 = some suffix8032 := by decide +kernel

private noncomputable def run_root_3_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_3.v).add T4_6.v).add v.v) T1_4 T2_6 T3_3 T4_6 v

private theorem ok_root_3_6_0 : run_root_3_6 T5_0 suffix8032 = some suffix8037 := by decide +kernel

private theorem ok_root_3_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.l T3_3.l T4_6.l T5_1.l suffix8038 = some suffix8050 := by decide +kernel

private theorem ok_root_3_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.l T3_3.l T4_6.l T5_1.r suffix8050 = some suffix8088 := by decide +kernel

private theorem ok_root_3_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.l T3_3.l T4_6.r T5_1.l suffix8088 = some suffix8089 := by decide +kernel

private theorem ok_root_3_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.l T3_3.l T4_6.r T5_1.r suffix8089 = some suffix8094 := by decide +kernel

private theorem ok_root_3_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.l T3_3.r T4_6.l T5_1.l suffix8094 = some suffix8096 := by decide +kernel

private theorem ok_root_3_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.l T3_3.r T4_6.l T5_1.r suffix8096 = some suffix8101 := by decide +kernel

private theorem ok_root_3_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.l T3_3.r T4_6.r T5_1.l suffix8101 = some suffix8101 := by decide +kernel

private theorem ok_root_3_6_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.l T3_3.r T4_6.r T5_1.r suffix8101 = some suffix8102 := by decide +kernel

private theorem ok_root_3_6_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.r T3_3.l T4_6.l T5_1.l suffix8102 = some suffix8102 := by decide +kernel

private theorem ok_root_3_6_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.r T3_3.l T4_6.l T5_1.r suffix8102 = some suffix8103 := by decide +kernel

private theorem ok_root_3_6_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.r T3_3.l T4_6.r T5_1.l suffix8103 = some suffix8103 := by decide +kernel

private theorem ok_root_3_6_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.r T3_3.l T4_6.r T5_1.r suffix8103 = some suffix8103 := by decide +kernel

private theorem ok_root_3_6_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.r T3_3.r T4_6.l T5_1.l suffix8103 = some suffix8103 := by decide +kernel

private theorem ok_root_3_6_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.r T3_3.r T4_6.l T5_1.r suffix8103 = some suffix8103 := by decide +kernel

private theorem ok_root_3_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.r T3_3.r T4_6.r T5_1.l suffix8103 = some suffix8103 := by decide +kernel

private theorem ok_root_3_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.r T3_3.r T4_6.r T5_1.r suffix8103 = some suffix8103 := by decide +kernel

private theorem ok_root_3_6_1_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_1.l.l suffix8104 = some suffix8105 := by decide +kernel

private theorem ok_root_3_6_1_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_1.l.r suffix8105 = some suffix8138 := by decide +kernel

private theorem ok_root_3_6_1_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_1.l.l suffix8138 = some suffix8139 := by decide +kernel

private theorem ok_root_3_6_1_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_1.l.r suffix8139 = some suffix8172 := by decide +kernel

private theorem ok_root_3_6_1_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_1.l.l suffix8172 = some suffix8173 := by decide +kernel

private theorem ok_root_3_6_1_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_1.l.r suffix8173 = some suffix8198 := by decide +kernel

private theorem ok_root_3_6_1_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_1.l.l suffix8198 = some suffix8199 := by decide +kernel

private theorem ok_root_3_6_1_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_1.l.r suffix8199 = some suffix8230 := by decide +kernel

private theorem ok_root_3_6_1_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_1.l.l suffix8230 = some suffix8230 := by decide +kernel

private theorem ok_root_3_6_1_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_1.l.r suffix8230 = some suffix8231 := by decide +kernel

private theorem ok_root_3_6_1_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_1.l.l suffix8231 = some suffix8231 := by decide +kernel

private theorem ok_root_3_6_1_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_1.l.r suffix8231 = some suffix8232 := by decide +kernel

private theorem ok_root_3_6_1_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_1.l.l suffix8232 = some suffix8232 := by decide +kernel

private theorem ok_root_3_6_1_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_1.l.r suffix8232 = some suffix8233 := by decide +kernel

private theorem ok_root_3_6_1_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_1.l.l suffix8233 = some suffix8233 := by decide +kernel

private theorem ok_root_3_6_1_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_1.l.r suffix8233 = some suffix8234 := by decide +kernel

private theorem ok_root_3_6_1_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_1.l.l suffix8234 = some suffix8235 := by decide +kernel

private theorem ok_root_3_6_1_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_1.l.r suffix8235 = some suffix8268 := by decide +kernel

private theorem ok_root_3_6_1_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_1.l.l suffix8268 = some suffix8269 := by decide +kernel

private theorem ok_root_3_6_1_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_1.l.r suffix8269 = some suffix8302 := by decide +kernel

private theorem ok_root_3_6_1_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_1.l.l suffix8302 = some suffix8303 := by decide +kernel

private theorem ok_root_3_6_1_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_1.l.r suffix8303 = some suffix8334 := by decide +kernel

private theorem ok_root_3_6_1_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_1.l.l suffix8334 = some suffix8335 := by decide +kernel

private theorem ok_root_3_6_1_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_1.l.r suffix8335 = some suffix8368 := by decide +kernel

private theorem ok_root_3_6_1_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_1.l.l suffix8368 = some suffix8368 := by decide +kernel

private theorem ok_root_3_6_1_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_1.l.r suffix8368 = some suffix8369 := by decide +kernel

private theorem ok_root_3_6_1_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_1.l.l suffix8369 = some suffix8370 := by decide +kernel

private theorem ok_root_3_6_1_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_1.l.r suffix8370 = some suffix8371 := by decide +kernel

private theorem ok_root_3_6_1_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_1.l.l suffix8371 = some suffix8371 := by decide +kernel

private theorem ok_root_3_6_1_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_1.l.r suffix8371 = some suffix8372 := by decide +kernel

private theorem ok_root_3_6_1_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_1.l.l suffix8372 = some suffix8373 := by decide +kernel

private theorem ok_root_3_6_1_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_1.l.r suffix8373 = some suffix8374 := by decide +kernel

private theorem ok_root_3_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.l T3_3.l T4_6.l T5_1.l suffix8103 = some suffix8374 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_3.l T4_6.l T5_1.l suffix8104 = some suffix8374
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8234)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8230)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8105)
            · exact ok_root_3_6_1_b16_b0
            · exact ok_root_3_6_1_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8139)
            · exact ok_root_3_6_1_b16_b2
            · exact ok_root_3_6_1_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8173)
            · exact ok_root_3_6_1_b16_b4
            · exact ok_root_3_6_1_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8199)
            · exact ok_root_3_6_1_b16_b6
            · exact ok_root_3_6_1_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8230)
            · exact ok_root_3_6_1_b16_b8
            · exact ok_root_3_6_1_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8231)
            · exact ok_root_3_6_1_b16_b10
            · exact ok_root_3_6_1_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8232)
            · exact ok_root_3_6_1_b16_b12
            · exact ok_root_3_6_1_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8233)
            · exact ok_root_3_6_1_b16_b14
            · exact ok_root_3_6_1_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8302)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8235)
            · exact ok_root_3_6_1_b16_b16
            · exact ok_root_3_6_1_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8269)
            · exact ok_root_3_6_1_b16_b18
            · exact ok_root_3_6_1_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8303)
            · exact ok_root_3_6_1_b16_b20
            · exact ok_root_3_6_1_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8335)
            · exact ok_root_3_6_1_b16_b22
            · exact ok_root_3_6_1_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
            · exact ok_root_3_6_1_b16_b24
            · exact ok_root_3_6_1_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8370)
            · exact ok_root_3_6_1_b16_b26
            · exact ok_root_3_6_1_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8371)
            · exact ok_root_3_6_1_b16_b28
            · exact ok_root_3_6_1_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8373)
            · exact ok_root_3_6_1_b16_b30
            · exact ok_root_3_6_1_b16_b31

private theorem ok_root_3_6_1_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_1.r.l suffix8375 = some suffix8408 := by decide +kernel

private theorem ok_root_3_6_1_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_1.r.r suffix8408 = some suffix8409 := by decide +kernel

private theorem ok_root_3_6_1_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_1.r.l suffix8409 = some suffix8442 := by decide +kernel

private theorem ok_root_3_6_1_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_1.r.r suffix8442 = some suffix8471 := by decide +kernel

private theorem ok_root_3_6_1_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_1.r.l suffix8471 = some suffix8504 := by decide +kernel

private theorem ok_root_3_6_1_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_1.r.r suffix8504 = some suffix8505 := by decide +kernel

private theorem ok_root_3_6_1_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_1.r.l suffix8505 = some suffix8538 := by decide +kernel

private theorem ok_root_3_6_1_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_1.r.r suffix8538 = some suffix8571 := by decide +kernel

private theorem ok_root_3_6_1_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_1.r.l suffix8571 = some suffix8572 := by decide +kernel

private theorem ok_root_3_6_1_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_1.r.r suffix8572 = some suffix8573 := by decide +kernel

private theorem ok_root_3_6_1_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_1.r.l suffix8573 = some suffix8574 := by decide +kernel

private theorem ok_root_3_6_1_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_1.r.r suffix8574 = some suffix8575 := by decide +kernel

private theorem ok_root_3_6_1_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_1.r.l suffix8575 = some suffix8576 := by decide +kernel

private theorem ok_root_3_6_1_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_1.r.r suffix8576 = some suffix8577 := by decide +kernel

private theorem ok_root_3_6_1_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_1.r.l suffix8577 = some suffix8578 := by decide +kernel

private theorem ok_root_3_6_1_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_1.r.r suffix8578 = some suffix8579 := by decide +kernel

private theorem ok_root_3_6_1_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_1.r.l suffix8579 = some suffix8610 := by decide +kernel

private theorem ok_root_3_6_1_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_1.r.r suffix8610 = some suffix8611 := by decide +kernel

private theorem ok_root_3_6_1_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_1.r.l suffix8611 = some suffix8644 := by decide +kernel

private theorem ok_root_3_6_1_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_1.r.r suffix8644 = some suffix8675 := by decide +kernel

private theorem ok_root_3_6_1_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_1.r.l suffix8675 = some suffix8708 := by decide +kernel

private theorem ok_root_3_6_1_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_1.r.r suffix8708 = some suffix8709 := by decide +kernel

private theorem ok_root_3_6_1_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_1.r.l suffix8709 = some suffix8742 := by decide +kernel

private theorem ok_root_3_6_1_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_1.r.r suffix8742 = some suffix8775 := by decide +kernel

private theorem ok_root_3_6_1_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_1.r.l suffix8775 = some suffix8776 := by decide +kernel

private theorem ok_root_3_6_1_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_1.r.r suffix8776 = some suffix8777 := by decide +kernel

private theorem ok_root_3_6_1_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_1.r.l suffix8777 = some suffix8778 := by decide +kernel

private theorem ok_root_3_6_1_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_1.r.r suffix8778 = some suffix8779 := by decide +kernel

private theorem ok_root_3_6_1_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_1.r.l suffix8779 = some suffix8780 := by decide +kernel

private theorem ok_root_3_6_1_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_1.r.r suffix8780 = some suffix8781 := by decide +kernel

private theorem ok_root_3_6_1_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_1.r.l suffix8781 = some suffix8782 := by decide +kernel

private theorem ok_root_3_6_1_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_1.r.r suffix8782 = some suffix8783 := by decide +kernel

private theorem ok_root_3_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.l T3_3.l T4_6.l T5_1.r suffix8374 = some suffix8783 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_3.l T4_6.l T5_1.r suffix8375 = some suffix8783
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8579)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8571)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8408)
            · exact ok_root_3_6_1_b17_b0
            · exact ok_root_3_6_1_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8442)
            · exact ok_root_3_6_1_b17_b2
            · exact ok_root_3_6_1_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8504)
            · exact ok_root_3_6_1_b17_b4
            · exact ok_root_3_6_1_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8538)
            · exact ok_root_3_6_1_b17_b6
            · exact ok_root_3_6_1_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8573)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8572)
            · exact ok_root_3_6_1_b17_b8
            · exact ok_root_3_6_1_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8574)
            · exact ok_root_3_6_1_b17_b10
            · exact ok_root_3_6_1_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8576)
            · exact ok_root_3_6_1_b17_b12
            · exact ok_root_3_6_1_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8578)
            · exact ok_root_3_6_1_b17_b14
            · exact ok_root_3_6_1_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8775)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8610)
            · exact ok_root_3_6_1_b17_b16
            · exact ok_root_3_6_1_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
            · exact ok_root_3_6_1_b17_b18
            · exact ok_root_3_6_1_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8708)
            · exact ok_root_3_6_1_b17_b20
            · exact ok_root_3_6_1_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8742)
            · exact ok_root_3_6_1_b17_b22
            · exact ok_root_3_6_1_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8776)
            · exact ok_root_3_6_1_b17_b24
            · exact ok_root_3_6_1_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8778)
            · exact ok_root_3_6_1_b17_b26
            · exact ok_root_3_6_1_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8781)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8780)
            · exact ok_root_3_6_1_b17_b28
            · exact ok_root_3_6_1_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8782)
            · exact ok_root_3_6_1_b17_b30
            · exact ok_root_3_6_1_b17_b31

private theorem ok_root_3_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.l T3_3.l T4_6.r T5_1.l suffix8783 = some suffix8909 := by decide +kernel

private theorem ok_root_3_6_1_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.l suffix8910 = some suffix8930 := by decide +kernel

private theorem ok_root_3_6_1_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.r suffix8930 = some suffix8931 := by decide +kernel

private theorem ok_root_3_6_1_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.l suffix8931 = some suffix8932 := by decide +kernel

private theorem ok_root_3_6_1_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.r suffix8932 = some suffix8933 := by decide +kernel

private theorem ok_root_3_6_1_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.l suffix8933 = some suffix8960 := by decide +kernel

private theorem ok_root_3_6_1_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.r suffix8960 = some suffix8961 := by decide +kernel

private theorem ok_root_3_6_1_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.l suffix8961 = some suffix8962 := by decide +kernel

private theorem ok_root_3_6_1_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.r suffix8962 = some suffix8963 := by decide +kernel

private theorem ok_root_3_6_1_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.l suffix8963 = some suffix8964 := by decide +kernel

private theorem ok_root_3_6_1_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.r suffix8964 = some suffix8965 := by decide +kernel

private theorem ok_root_3_6_1_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.l suffix8965 = some suffix8965 := by decide +kernel

private theorem ok_root_3_6_1_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.r suffix8965 = some suffix8965 := by decide +kernel

private theorem ok_root_3_6_1_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.l suffix8965 = some suffix8966 := by decide +kernel

private theorem ok_root_3_6_1_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.r suffix8966 = some suffix8967 := by decide +kernel

private theorem ok_root_3_6_1_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.l suffix8967 = some suffix8967 := by decide +kernel

private theorem ok_root_3_6_1_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.r suffix8967 = some suffix8967 := by decide +kernel

private theorem ok_root_3_6_1_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.l suffix8967 = some suffix9000 := by decide +kernel

private theorem ok_root_3_6_1_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.r suffix9000 = some suffix9027 := by decide +kernel

private theorem ok_root_3_6_1_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.l suffix9027 = some suffix9043 := by decide +kernel

private theorem ok_root_3_6_1_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.r suffix9043 = some suffix9044 := by decide +kernel

private theorem ok_root_3_6_1_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.l suffix9044 = some suffix9077 := by decide +kernel

private theorem ok_root_3_6_1_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.r suffix9077 = some suffix9110 := by decide +kernel

private theorem ok_root_3_6_1_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.l suffix9110 = some suffix9135 := by decide +kernel

private theorem ok_root_3_6_1_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.r suffix9135 = some suffix9136 := by decide +kernel

private theorem ok_root_3_6_1_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.l suffix9136 = some suffix9150 := by decide +kernel

private theorem ok_root_3_6_1_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.r suffix9150 = some suffix9156 := by decide +kernel

private theorem ok_root_3_6_1_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.l suffix9156 = some suffix9157 := by decide +kernel

private theorem ok_root_3_6_1_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.r suffix9157 = some suffix9158 := by decide +kernel

private theorem ok_root_3_6_1_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.l suffix9158 = some suffix9183 := by decide +kernel

private theorem ok_root_3_6_1_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.r suffix9183 = some suffix9200 := by decide +kernel

private theorem ok_root_3_6_1_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.l suffix9200 = some suffix9201 := by decide +kernel

private theorem ok_root_3_6_1_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.r suffix9201 = some suffix9202 := by decide +kernel

private theorem ok_root_3_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.l T3_3.l T4_6.r T5_1.r suffix8909 = some suffix9202 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_6.l T3_3.l T4_6.r T5_1.r suffix8910 = some suffix9202
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8967)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8930)
            · exact ok_root_3_6_1_b19_b0
            · exact ok_root_3_6_1_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8932)
            · exact ok_root_3_6_1_b19_b2
            · exact ok_root_3_6_1_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8960)
            · exact ok_root_3_6_1_b19_b4
            · exact ok_root_3_6_1_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8962)
            · exact ok_root_3_6_1_b19_b6
            · exact ok_root_3_6_1_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8965)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8964)
            · exact ok_root_3_6_1_b19_b8
            · exact ok_root_3_6_1_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8965)
            · exact ok_root_3_6_1_b19_b10
            · exact ok_root_3_6_1_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8966)
            · exact ok_root_3_6_1_b19_b12
            · exact ok_root_3_6_1_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8967)
            · exact ok_root_3_6_1_b19_b14
            · exact ok_root_3_6_1_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9136)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9000)
            · exact ok_root_3_6_1_b19_b16
            · exact ok_root_3_6_1_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9043)
            · exact ok_root_3_6_1_b19_b18
            · exact ok_root_3_6_1_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9077)
            · exact ok_root_3_6_1_b19_b20
            · exact ok_root_3_6_1_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9135)
            · exact ok_root_3_6_1_b19_b22
            · exact ok_root_3_6_1_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9150)
            · exact ok_root_3_6_1_b19_b24
            · exact ok_root_3_6_1_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9157)
            · exact ok_root_3_6_1_b19_b26
            · exact ok_root_3_6_1_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9183)
            · exact ok_root_3_6_1_b19_b28
            · exact ok_root_3_6_1_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9201)
            · exact ok_root_3_6_1_b19_b30
            · exact ok_root_3_6_1_b19_b31

private theorem ok_root_3_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.l T3_3.r T4_6.l T5_1.l suffix9202 = some suffix9279 := by decide +kernel

private theorem ok_root_3_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.l T3_3.r T4_6.l T5_1.r suffix9279 = some suffix9451 := by decide +kernel

private theorem ok_root_3_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.l T3_3.r T4_6.r T5_1.l suffix9451 = some suffix9488 := by decide +kernel

private theorem ok_root_3_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.l T3_3.r T4_6.r T5_1.r suffix9488 = some suffix9646 := by decide +kernel

private theorem ok_root_3_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.r T3_3.l T4_6.l T5_1.l suffix9646 = some suffix9647 := by decide +kernel

private theorem ok_root_3_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.r T3_3.l T4_6.l T5_1.r suffix9647 = some suffix9648 := by decide +kernel

private theorem ok_root_3_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.r T3_3.l T4_6.r T5_1.l suffix9648 = some suffix9648 := by decide +kernel

private theorem ok_root_3_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.r T3_3.l T4_6.r T5_1.r suffix9648 = some suffix9651 := by decide +kernel

private theorem ok_root_3_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.r T3_3.r T4_6.l T5_1.l suffix9651 = some suffix9652 := by decide +kernel

private theorem ok_root_3_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.r T3_3.r T4_6.l T5_1.r suffix9652 = some suffix9653 := by decide +kernel

private theorem ok_root_3_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.r T3_3.r T4_6.r T5_1.l suffix9653 = some suffix9653 := by decide +kernel

private theorem ok_root_3_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.r T3_3.r T4_6.r T5_1.r suffix9653 = some suffix9657 := by decide +kernel

private theorem ok_root_3_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_3.v).add T4_6.v).add T5_1.v) T1_4 T2_6 T3_3 T4_6 T5_1 suffix8037 = some suffix9657 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_6 T3_3 T4_6 T5_1 suffix8038 = some suffix9657
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8102)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8050)
            · exact ok_root_3_6_1_b0
            · exact ok_root_3_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8089)
            · exact ok_root_3_6_1_b2
            · exact ok_root_3_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8096)
            · exact ok_root_3_6_1_b4
            · exact ok_root_3_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
            · exact ok_root_3_6_1_b6
            · exact ok_root_3_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8102)
            · exact ok_root_3_6_1_b8
            · exact ok_root_3_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
            · exact ok_root_3_6_1_b10
            · exact ok_root_3_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
            · exact ok_root_3_6_1_b12
            · exact ok_root_3_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
            · exact ok_root_3_6_1_b14
            · exact ok_root_3_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9646)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9202)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8374)
            · exact ok_root_3_6_1_b16
            · exact ok_root_3_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8909)
            · exact ok_root_3_6_1_b18
            · exact ok_root_3_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9279)
            · exact ok_root_3_6_1_b20
            · exact ok_root_3_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9488)
            · exact ok_root_3_6_1_b22
            · exact ok_root_3_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9647)
            · exact ok_root_3_6_1_b24
            · exact ok_root_3_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9648)
            · exact ok_root_3_6_1_b26
            · exact ok_root_3_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
            · exact ok_root_3_6_1_b28
            · exact ok_root_3_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9653)
            · exact ok_root_3_6_1_b30
            · exact ok_root_3_6_1_b31

private theorem ok_root_3_6_2 : run_root_3_6 T5_2 suffix9657 = some suffix9722 := by decide +kernel

private theorem ok_root_3_6_3 : run_root_3_6 T5_3 suffix9722 = some suffix9723 := by decide +kernel

private theorem ok_root_3_6_4 : run_root_3_6 T5_4 suffix9723 = some suffix9724 := by decide +kernel

private theorem ok_root_3_6_5 : run_root_3_6 T5_5 suffix9724 = some suffix9725 := by decide +kernel

private theorem ok_root_3_6_6 : run_root_3_6 T5_6 suffix9725 = some suffix9725 := by decide +kernel

private theorem ok_root_3_6_7 : run_root_3_6 T5_7 suffix9725 = some suffix9725 := by decide +kernel

private theorem ok_root_3_6_8 : run_root_3_6 T5_8 suffix9725 = some suffix9725 := by decide +kernel

private theorem ok_root_3_6_9 : run_root_3_6 T5_9 suffix9725 = some suffix9725 := by decide +kernel

private theorem ok_root_3_6_10 : run_root_3_6 T5_10 suffix9725 = some suffix9725 := by decide +kernel

private theorem ok_root_3_6_11 : run_root_3_6 T5_11 suffix9725 = some suffix9725 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix8032 = some suffix9725 := by
  have h12 : allH [] run_root_3_6 suffix9725 = some suffix9725 := rfl
  have h11 := prepend (f := run_root_3_6) ok_root_3_6_11 h12
  have h10 := prepend (f := run_root_3_6) ok_root_3_6_10 h11
  have h9 := prepend (f := run_root_3_6) ok_root_3_6_9 h10
  have h8 := prepend (f := run_root_3_6) ok_root_3_6_8 h9
  have h7 := prepend (f := run_root_3_6) ok_root_3_6_7 h8
  have h6 := prepend (f := run_root_3_6) ok_root_3_6_6 h7
  have h5 := prepend (f := run_root_3_6) ok_root_3_6_5 h6
  have h4 := prepend (f := run_root_3_6) ok_root_3_6_4 h5
  have h3 := prepend (f := run_root_3_6) ok_root_3_6_3 h4
  have h2 := prepend (f := run_root_3_6) ok_root_3_6_2 h3
  have h1 := prepend (f := run_root_3_6) ok_root_3_6_1 h2
  have h0 := prepend (f := run_root_3_6) ok_root_3_6_0 h1
  exact h0

private theorem ok_root_3_7 : run_root_3 T4_7 suffix9725 = some suffix9733 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix9733 = some suffix9735 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix9735 = some suffix9737 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix9737 = some suffix9738 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix9738 = some suffix9738 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix7987 = some suffix9738 := by
  have h12 : allH [] run_root_3 suffix9738 = some suffix9738 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix9738 = some suffix9780 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix9780 = some suffix9803 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix9803 = some suffix9821 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix9821 = some suffix9896 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix9896 = some suffix10015 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix10015 = some suffix10025 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix10025 = some suffix10026 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix10026 = some suffix10028 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_6.v) T1_4 T2_6 L3 L4 L5 suffix0 = some suffix10028 := by
  have h12 : allH [] run_root suffix10028 = some suffix10028 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_6 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_06

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_4_6 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_6 L3 L4 L5 hs_4_6 = true := by
  rw [Replay04_06.original]
  exact Replay04_06.checked
#print axioms sub2_4_6
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_4_6 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
