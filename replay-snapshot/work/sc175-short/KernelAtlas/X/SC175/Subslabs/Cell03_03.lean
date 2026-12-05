import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell03_03
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_3.v).add v.v) T1_3 T2_3 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix22 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix22 = some suffix83 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_3.v).add T3_2.v).add v.v) T1_3 T2_3 T3_2 v L5

private noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_2.v).add T4_0.v).add v.v) T1_3 T2_3 T3_2 T4_0 v

private theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix83 = some suffix83 := by decide +kernel

private theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix83 = some suffix83 := by decide +kernel

private theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix83 = some suffix83 := by decide +kernel

private theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix83 = some suffix83 := by decide +kernel

private theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix83 = some suffix83 := by decide +kernel

private theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix83 = some suffix84 := by decide +kernel

private theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix84 = some suffix235 := by decide +kernel

private theorem ok_root_2_0_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.l T4_0.l T5_7.l suffix236 = some suffix237 := by decide +kernel

private theorem ok_root_2_0_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.l T4_0.l T5_7.r suffix237 = some suffix238 := by decide +kernel

private theorem ok_root_2_0_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.l T4_0.r T5_7.l suffix238 = some suffix238 := by decide +kernel

private theorem ok_root_2_0_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.l T4_0.r T5_7.r suffix238 = some suffix238 := by decide +kernel

private theorem ok_root_2_0_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.r T4_0.l T5_7.l suffix238 = some suffix250 := by decide +kernel

private theorem ok_root_2_0_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.r T4_0.l T5_7.r suffix250 = some suffix251 := by decide +kernel

private theorem ok_root_2_0_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.r T4_0.r T5_7.l suffix251 = some suffix252 := by decide +kernel

private theorem ok_root_2_0_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.r T4_0.r T5_7.r suffix252 = some suffix253 := by decide +kernel

private theorem ok_root_2_0_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.l T4_0.l T5_7.l suffix253 = some suffix265 := by decide +kernel

private theorem ok_root_2_0_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.l T4_0.l T5_7.r suffix265 = some suffix266 := by decide +kernel

private theorem ok_root_2_0_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.l T4_0.r T5_7.l suffix266 = some suffix267 := by decide +kernel

private theorem ok_root_2_0_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.l T4_0.r T5_7.r suffix267 = some suffix267 := by decide +kernel

private theorem ok_root_2_0_7_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.l suffix268 = some suffix301 := by decide +kernel

private theorem ok_root_2_0_7_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.r suffix301 = some suffix302 := by decide +kernel

private theorem ok_root_2_0_7_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.l suffix302 = some suffix303 := by decide +kernel

private theorem ok_root_2_0_7_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.r suffix303 = some suffix304 := by decide +kernel

private theorem ok_root_2_0_7_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.l suffix304 = some suffix337 := by decide +kernel

private theorem ok_root_2_0_7_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.r suffix337 = some suffix369 := by decide +kernel

private theorem ok_root_2_0_7_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.l suffix369 = some suffix370 := by decide +kernel

private theorem ok_root_2_0_7_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.r suffix370 = some suffix371 := by decide +kernel

private theorem ok_root_2_0_7_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.l suffix371 = some suffix404 := by decide +kernel

private theorem ok_root_2_0_7_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.r suffix404 = some suffix435 := by decide +kernel

private theorem ok_root_2_0_7_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.l suffix435 = some suffix436 := by decide +kernel

private theorem ok_root_2_0_7_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.r suffix436 = some suffix437 := by decide +kernel

private theorem ok_root_2_0_7_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.l suffix437 = some suffix470 := by decide +kernel

private theorem ok_root_2_0_7_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.r suffix470 = some suffix503 := by decide +kernel

private theorem ok_root_2_0_7_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.l suffix503 = some suffix536 := by decide +kernel

private theorem ok_root_2_0_7_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.r suffix536 = some suffix569 := by decide +kernel

private theorem ok_root_2_0_7_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.l suffix569 = some suffix570 := by decide +kernel

private theorem ok_root_2_0_7_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.r suffix570 = some suffix571 := by decide +kernel

private theorem ok_root_2_0_7_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.l suffix571 = some suffix572 := by decide +kernel

private theorem ok_root_2_0_7_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.r suffix572 = some suffix573 := by decide +kernel

private theorem ok_root_2_0_7_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.l suffix573 = some suffix574 := by decide +kernel

private theorem ok_root_2_0_7_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.r suffix574 = some suffix575 := by decide +kernel

private theorem ok_root_2_0_7_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.l suffix575 = some suffix576 := by decide +kernel

private theorem ok_root_2_0_7_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.r suffix576 = some suffix577 := by decide +kernel

private theorem ok_root_2_0_7_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.l suffix577 = some suffix578 := by decide +kernel

private theorem ok_root_2_0_7_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.r suffix578 = some suffix579 := by decide +kernel

private theorem ok_root_2_0_7_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.l suffix579 = some suffix580 := by decide +kernel

private theorem ok_root_2_0_7_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.r suffix580 = some suffix581 := by decide +kernel

private theorem ok_root_2_0_7_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.l suffix581 = some suffix614 := by decide +kernel

private theorem ok_root_2_0_7_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.r suffix614 = some suffix615 := by decide +kernel

private theorem ok_root_2_0_7_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.l suffix615 = some suffix616 := by decide +kernel

private theorem ok_root_2_0_7_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.r suffix616 = some suffix617 := by decide +kernel

private theorem ok_root_2_0_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.r T4_0.l T5_7.l suffix267 = some suffix617 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_3.r T3_2.r T4_0.l T5_7.l suffix268 = some suffix617
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix371)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix304)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix301)
            · exact ok_root_2_0_7_b12_b0
            · exact ok_root_2_0_7_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix303)
            · exact ok_root_2_0_7_b12_b2
            · exact ok_root_2_0_7_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix337)
            · exact ok_root_2_0_7_b12_b4
            · exact ok_root_2_0_7_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix370)
            · exact ok_root_2_0_7_b12_b6
            · exact ok_root_2_0_7_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
            · exact ok_root_2_0_7_b12_b8
            · exact ok_root_2_0_7_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix436)
            · exact ok_root_2_0_7_b12_b10
            · exact ok_root_2_0_7_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_0_7_b12_b12
            · exact ok_root_2_0_7_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix536)
            · exact ok_root_2_0_7_b12_b14
            · exact ok_root_2_0_7_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_2_0_7_b12_b16
            · exact ok_root_2_0_7_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
            · exact ok_root_2_0_7_b12_b18
            · exact ok_root_2_0_7_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
            · exact ok_root_2_0_7_b12_b20
            · exact ok_root_2_0_7_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix576)
            · exact ok_root_2_0_7_b12_b22
            · exact ok_root_2_0_7_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix581)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
            · exact ok_root_2_0_7_b12_b24
            · exact ok_root_2_0_7_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix580)
            · exact ok_root_2_0_7_b12_b26
            · exact ok_root_2_0_7_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
            · exact ok_root_2_0_7_b12_b28
            · exact ok_root_2_0_7_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
            · exact ok_root_2_0_7_b12_b30
            · exact ok_root_2_0_7_b12_b31

private theorem ok_root_2_0_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.r T4_0.l T5_7.r suffix617 = some suffix633 := by decide +kernel

private theorem ok_root_2_0_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.r T4_0.r T5_7.l suffix633 = some suffix647 := by decide +kernel

private theorem ok_root_2_0_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.r T4_0.r T5_7.r suffix647 = some suffix651 := by decide +kernel

private theorem ok_root_2_0_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.l T4_0.l T5_7.l suffix651 = some suffix651 := by decide +kernel

private theorem ok_root_2_0_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.l T4_0.l T5_7.r suffix651 = some suffix651 := by decide +kernel

private theorem ok_root_2_0_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.l T4_0.r T5_7.l suffix651 = some suffix651 := by decide +kernel

private theorem ok_root_2_0_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.l T4_0.r T5_7.r suffix651 = some suffix651 := by decide +kernel

private theorem ok_root_2_0_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.r T4_0.l T5_7.l suffix651 = some suffix652 := by decide +kernel

private theorem ok_root_2_0_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.r T4_0.l T5_7.r suffix652 = some suffix652 := by decide +kernel

private theorem ok_root_2_0_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.r T4_0.r T5_7.l suffix652 = some suffix652 := by decide +kernel

private theorem ok_root_2_0_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.r T4_0.r T5_7.r suffix652 = some suffix652 := by decide +kernel

private theorem ok_root_2_0_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.l T4_0.l T5_7.l suffix652 = some suffix653 := by decide +kernel

private theorem ok_root_2_0_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.l T4_0.l T5_7.r suffix653 = some suffix653 := by decide +kernel

private theorem ok_root_2_0_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.l T4_0.r T5_7.l suffix653 = some suffix653 := by decide +kernel

private theorem ok_root_2_0_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.l T4_0.r T5_7.r suffix653 = some suffix653 := by decide +kernel

private theorem ok_root_2_0_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.r T4_0.l T5_7.l suffix653 = some suffix661 := by decide +kernel

private theorem ok_root_2_0_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.r T4_0.l T5_7.r suffix661 = some suffix662 := by decide +kernel

private theorem ok_root_2_0_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.r T4_0.r T5_7.l suffix662 = some suffix663 := by decide +kernel

private theorem ok_root_2_0_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.r T4_0.r T5_7.r suffix663 = some suffix664 := by decide +kernel

private theorem ok_root_2_0_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_2.v).add T4_0.v).add T5_7.v) T1_3 T2_3 T3_2 T4_0 T5_7 suffix235 = some suffix664 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_3 T3_2 T4_0 T5_7 suffix236 = some suffix664
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix238)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix237)
            · exact ok_root_2_0_7_b0
            · exact ok_root_2_0_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix238)
            · exact ok_root_2_0_7_b2
            · exact ok_root_2_0_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix250)
            · exact ok_root_2_0_7_b4
            · exact ok_root_2_0_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix252)
            · exact ok_root_2_0_7_b6
            · exact ok_root_2_0_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix267)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix265)
            · exact ok_root_2_0_7_b8
            · exact ok_root_2_0_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix267)
            · exact ok_root_2_0_7_b10
            · exact ok_root_2_0_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
            · exact ok_root_2_0_7_b12
            · exact ok_root_2_0_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
            · exact ok_root_2_0_7_b14
            · exact ok_root_2_0_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
            · exact ok_root_2_0_7_b16
            · exact ok_root_2_0_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
            · exact ok_root_2_0_7_b18
            · exact ok_root_2_0_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
            · exact ok_root_2_0_7_b20
            · exact ok_root_2_0_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
            · exact ok_root_2_0_7_b22
            · exact ok_root_2_0_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
            · exact ok_root_2_0_7_b24
            · exact ok_root_2_0_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
            · exact ok_root_2_0_7_b26
            · exact ok_root_2_0_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
            · exact ok_root_2_0_7_b28
            · exact ok_root_2_0_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_2_0_7_b30
            · exact ok_root_2_0_7_b31

private theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix664 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix666 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_10 : run_root_2_0 T5_10 suffix666 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_11 : run_root_2_0 T5_11 suffix666 = some suffix666 := by decide +kernel

private theorem ok_root_2_0 : run_root_2 T4_0 suffix83 = some suffix666 := by
  have h12 : allH [] run_root_2_0 suffix666 = some suffix666 := rfl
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

private theorem ok_root_2_1 : run_root_2 T4_1 suffix666 = some suffix669 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix669 = some suffix669 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix669 = some suffix669 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix669 = some suffix669 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix669 = some suffix670 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix670 = some suffix671 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix671 = some suffix673 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix673 = some suffix676 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix676 = some suffix678 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix678 = some suffix710 := by decide +kernel

private noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_2.v).add T4_11.v).add v.v) T1_3 T2_3 T3_2 T4_11 v

private theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix710 = some suffix710 := by decide +kernel

private theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix710 = some suffix710 := by decide +kernel

private theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix710 = some suffix710 := by decide +kernel

private theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix710 = some suffix710 := by decide +kernel

private theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix710 = some suffix710 := by decide +kernel

private theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix710 = some suffix715 := by decide +kernel

private theorem ok_root_2_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.l T3_2.l T4_11.l T5_6.l suffix716 = some suffix723 := by decide +kernel

private theorem ok_root_2_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.l T3_2.l T4_11.l T5_6.r suffix723 = some suffix813 := by decide +kernel

private theorem ok_root_2_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.l T3_2.l T4_11.r T5_6.l suffix813 = some suffix817 := by decide +kernel

private theorem ok_root_2_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_3.l T3_2.l T4_11.r T5_6.r suffix817 = some suffix881 := by decide +kernel

private theorem ok_root_2_11_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.l T3_2.r T4_11.l T5_6.l suffix881 = some suffix884 := by decide +kernel

private theorem ok_root_2_11_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.l T3_2.r T4_11.l T5_6.r suffix884 = some suffix893 := by decide +kernel

private theorem ok_root_2_11_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.l T3_2.r T4_11.r T5_6.l suffix893 = some suffix897 := by decide +kernel

private theorem ok_root_2_11_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_3.l T3_2.r T4_11.r T5_6.r suffix897 = some suffix934 := by decide +kernel

private theorem ok_root_2_11_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.r T3_2.l T4_11.l T5_6.l suffix934 = some suffix1041 := by decide +kernel

private theorem ok_root_2_11_6_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.l suffix1042 = some suffix1057 := by decide +kernel

private theorem ok_root_2_11_6_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.r suffix1057 = some suffix1058 := by decide +kernel

private theorem ok_root_2_11_6_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.l suffix1058 = some suffix1083 := by decide +kernel

private theorem ok_root_2_11_6_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.r suffix1083 = some suffix1102 := by decide +kernel

private theorem ok_root_2_11_6_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.l suffix1102 = some suffix1126 := by decide +kernel

private theorem ok_root_2_11_6_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.r suffix1126 = some suffix1127 := by decide +kernel

private theorem ok_root_2_11_6_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.l suffix1127 = some suffix1160 := by decide +kernel

private theorem ok_root_2_11_6_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.r suffix1160 = some suffix1193 := by decide +kernel

private theorem ok_root_2_11_6_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.l suffix1193 = some suffix1194 := by decide +kernel

private theorem ok_root_2_11_6_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.r suffix1194 = some suffix1195 := by decide +kernel

private theorem ok_root_2_11_6_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.l suffix1195 = some suffix1209 := by decide +kernel

private theorem ok_root_2_11_6_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.r suffix1209 = some suffix1210 := by decide +kernel

private theorem ok_root_2_11_6_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.l suffix1210 = some suffix1234 := by decide +kernel

private theorem ok_root_2_11_6_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.r suffix1234 = some suffix1235 := by decide +kernel

private theorem ok_root_2_11_6_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.l suffix1235 = some suffix1268 := by decide +kernel

private theorem ok_root_2_11_6_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.r suffix1268 = some suffix1301 := by decide +kernel

private theorem ok_root_2_11_6_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.l suffix1301 = some suffix1302 := by decide +kernel

private theorem ok_root_2_11_6_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.r suffix1302 = some suffix1303 := by decide +kernel

private theorem ok_root_2_11_6_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.l suffix1303 = some suffix1304 := by decide +kernel

private theorem ok_root_2_11_6_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.r suffix1304 = some suffix1305 := by decide +kernel

private theorem ok_root_2_11_6_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.l suffix1305 = some suffix1306 := by decide +kernel

private theorem ok_root_2_11_6_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.r suffix1306 = some suffix1307 := by decide +kernel

private theorem ok_root_2_11_6_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.l suffix1307 = some suffix1319 := by decide +kernel

private theorem ok_root_2_11_6_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.r suffix1319 = some suffix1328 := by decide +kernel

private theorem ok_root_2_11_6_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.l suffix1328 = some suffix1329 := by decide +kernel

private theorem ok_root_2_11_6_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.r suffix1329 = some suffix1329 := by decide +kernel

private theorem ok_root_2_11_6_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.l suffix1329 = some suffix1330 := by decide +kernel

private theorem ok_root_2_11_6_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.r suffix1330 = some suffix1331 := by decide +kernel

private theorem ok_root_2_11_6_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.l suffix1331 = some suffix1332 := by decide +kernel

private theorem ok_root_2_11_6_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.r suffix1332 = some suffix1333 := by decide +kernel

private theorem ok_root_2_11_6_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.l suffix1333 = some suffix1351 := by decide +kernel

private theorem ok_root_2_11_6_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.r suffix1351 = some suffix1367 := by decide +kernel

private theorem ok_root_2_11_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.r T3_2.l T4_11.l T5_6.r suffix1041 = some suffix1367 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_3.r T3_2.l T4_11.l T5_6.r suffix1042 = some suffix1367
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1301)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
            · exact ok_root_2_11_6_b9_b0
            · exact ok_root_2_11_6_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1083)
            · exact ok_root_2_11_6_b9_b2
            · exact ok_root_2_11_6_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1126)
            · exact ok_root_2_11_6_b9_b4
            · exact ok_root_2_11_6_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1160)
            · exact ok_root_2_11_6_b9_b6
            · exact ok_root_2_11_6_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
            · exact ok_root_2_11_6_b9_b8
            · exact ok_root_2_11_6_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
            · exact ok_root_2_11_6_b9_b10
            · exact ok_root_2_11_6_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1234)
            · exact ok_root_2_11_6_b9_b12
            · exact ok_root_2_11_6_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
            · exact ok_root_2_11_6_b9_b14
            · exact ok_root_2_11_6_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1328)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1305)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
            · exact ok_root_2_11_6_b9_b16
            · exact ok_root_2_11_6_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1304)
            · exact ok_root_2_11_6_b9_b18
            · exact ok_root_2_11_6_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1306)
            · exact ok_root_2_11_6_b9_b20
            · exact ok_root_2_11_6_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
            · exact ok_root_2_11_6_b9_b22
            · exact ok_root_2_11_6_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1329)
            · exact ok_root_2_11_6_b9_b24
            · exact ok_root_2_11_6_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_2_11_6_b9_b26
            · exact ok_root_2_11_6_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1332)
            · exact ok_root_2_11_6_b9_b28
            · exact ok_root_2_11_6_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
            · exact ok_root_2_11_6_b9_b30
            · exact ok_root_2_11_6_b9_b31

private theorem ok_root_2_11_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.r T3_2.l T4_11.r T5_6.l suffix1367 = some suffix1391 := by decide +kernel

private theorem ok_root_2_11_6_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.l suffix1392 = some suffix1393 := by decide +kernel

private theorem ok_root_2_11_6_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.r suffix1393 = some suffix1394 := by decide +kernel

private theorem ok_root_2_11_6_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.l suffix1394 = some suffix1395 := by decide +kernel

private theorem ok_root_2_11_6_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.r suffix1395 = some suffix1396 := by decide +kernel

private theorem ok_root_2_11_6_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.r.l T5_6.r.l suffix1396 = some suffix1427 := by decide +kernel

private theorem ok_root_2_11_6_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.r.l T5_6.r.r suffix1427 = some suffix1460 := by decide +kernel

private theorem ok_root_2_11_6_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.r.r T5_6.r.l suffix1460 = some suffix1461 := by decide +kernel

private theorem ok_root_2_11_6_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.r.r T5_6.r.r suffix1461 = some suffix1494 := by decide +kernel

private theorem ok_root_2_11_6_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.r.l T5_6.r.l suffix1494 = some suffix1495 := by decide +kernel

private theorem ok_root_2_11_6_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.r.l T5_6.r.r suffix1495 = some suffix1496 := by decide +kernel

private theorem ok_root_2_11_6_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.r.r T5_6.r.l suffix1496 = some suffix1497 := by decide +kernel

private theorem ok_root_2_11_6_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.r.r T5_6.r.r suffix1497 = some suffix1498 := by decide +kernel

private theorem ok_root_2_11_6_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.r.l T5_6.r.l suffix1498 = some suffix1528 := by decide +kernel

private theorem ok_root_2_11_6_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.r.l T5_6.r.r suffix1528 = some suffix1561 := by decide +kernel

private theorem ok_root_2_11_6_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.r.r T5_6.r.l suffix1561 = some suffix1562 := by decide +kernel

private theorem ok_root_2_11_6_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.r.r T5_6.r.r suffix1562 = some suffix1592 := by decide +kernel

private theorem ok_root_2_11_6_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.l suffix1592 = some suffix1593 := by decide +kernel

private theorem ok_root_2_11_6_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.r suffix1593 = some suffix1594 := by decide +kernel

private theorem ok_root_2_11_6_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.l suffix1594 = some suffix1594 := by decide +kernel

private theorem ok_root_2_11_6_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.r suffix1594 = some suffix1595 := by decide +kernel

private theorem ok_root_2_11_6_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.r.l T5_6.r.l suffix1595 = some suffix1604 := by decide +kernel

private theorem ok_root_2_11_6_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.r.l T5_6.r.r suffix1604 = some suffix1621 := by decide +kernel

private theorem ok_root_2_11_6_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.r.r T5_6.r.l suffix1621 = some suffix1622 := by decide +kernel

private theorem ok_root_2_11_6_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.r.r T5_6.r.r suffix1622 = some suffix1623 := by decide +kernel

private theorem ok_root_2_11_6_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.r.l T5_6.r.l suffix1623 = some suffix1624 := by decide +kernel

private theorem ok_root_2_11_6_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.r.l T5_6.r.r suffix1624 = some suffix1625 := by decide +kernel

private theorem ok_root_2_11_6_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.r.r T5_6.r.l suffix1625 = some suffix1625 := by decide +kernel

private theorem ok_root_2_11_6_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.r.r T5_6.r.r suffix1625 = some suffix1625 := by decide +kernel

private theorem ok_root_2_11_6_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.r.l T5_6.r.l suffix1625 = some suffix1636 := by decide +kernel

private theorem ok_root_2_11_6_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.r.l T5_6.r.r suffix1636 = some suffix1661 := by decide +kernel

private theorem ok_root_2_11_6_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.r.r T5_6.r.l suffix1661 = some suffix1662 := by decide +kernel

private theorem ok_root_2_11_6_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.r.r T5_6.r.r suffix1662 = some suffix1663 := by decide +kernel

private theorem ok_root_2_11_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_3.r T3_2.l T4_11.r T5_6.r suffix1391 = some suffix1663 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_3.r T3_2.l T4_11.r T5_6.r suffix1392 = some suffix1663
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1592)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1494)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_2_11_6_b11_b0
            · exact ok_root_2_11_6_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1395)
            · exact ok_root_2_11_6_b11_b2
            · exact ok_root_2_11_6_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
            · exact ok_root_2_11_6_b11_b4
            · exact ok_root_2_11_6_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1461)
            · exact ok_root_2_11_6_b11_b6
            · exact ok_root_2_11_6_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1498)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1495)
            · exact ok_root_2_11_6_b11_b8
            · exact ok_root_2_11_6_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1497)
            · exact ok_root_2_11_6_b11_b10
            · exact ok_root_2_11_6_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1528)
            · exact ok_root_2_11_6_b11_b12
            · exact ok_root_2_11_6_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1562)
            · exact ok_root_2_11_6_b11_b14
            · exact ok_root_2_11_6_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1595)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1593)
            · exact ok_root_2_11_6_b11_b16
            · exact ok_root_2_11_6_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1594)
            · exact ok_root_2_11_6_b11_b18
            · exact ok_root_2_11_6_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1604)
            · exact ok_root_2_11_6_b11_b20
            · exact ok_root_2_11_6_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
            · exact ok_root_2_11_6_b11_b22
            · exact ok_root_2_11_6_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
            · exact ok_root_2_11_6_b11_b24
            · exact ok_root_2_11_6_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
            · exact ok_root_2_11_6_b11_b26
            · exact ok_root_2_11_6_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1636)
            · exact ok_root_2_11_6_b11_b28
            · exact ok_root_2_11_6_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
            · exact ok_root_2_11_6_b11_b30
            · exact ok_root_2_11_6_b11_b31

private theorem ok_root_2_11_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.r T3_2.r T4_11.l T5_6.l suffix1663 = some suffix1804 := by decide +kernel

private theorem ok_root_2_11_6_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_11.l.l T5_6.r.l suffix1805 = some suffix1817 := by decide +kernel

private theorem ok_root_2_11_6_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_11.l.l T5_6.r.r suffix1817 = some suffix1818 := by decide +kernel

private theorem ok_root_2_11_6_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_11.l.r T5_6.r.l suffix1818 = some suffix1851 := by decide +kernel

private theorem ok_root_2_11_6_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_11.l.r T5_6.r.r suffix1851 = some suffix1883 := by decide +kernel

private theorem ok_root_2_11_6_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_11.l.l T5_6.r.l suffix1883 = some suffix1884 := by decide +kernel

private theorem ok_root_2_11_6_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_11.l.l T5_6.r.r suffix1884 = some suffix1885 := by decide +kernel

private theorem ok_root_2_11_6_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_11.l.r T5_6.r.l suffix1885 = some suffix1886 := by decide +kernel

private theorem ok_root_2_11_6_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_11.l.r T5_6.r.r suffix1886 = some suffix1887 := by decide +kernel

private theorem ok_root_2_11_6_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_11.l.l T5_6.r.l suffix1887 = some suffix1908 := by decide +kernel

private theorem ok_root_2_11_6_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_11.l.l T5_6.r.r suffix1908 = some suffix1909 := by decide +kernel

private theorem ok_root_2_11_6_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_11.l.r T5_6.r.l suffix1909 = some suffix1942 := by decide +kernel

private theorem ok_root_2_11_6_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_11.l.r T5_6.r.r suffix1942 = some suffix1975 := by decide +kernel

private theorem ok_root_2_11_6_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_11.l.l T5_6.r.l suffix1975 = some suffix1976 := by decide +kernel

private theorem ok_root_2_11_6_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_11.l.l T5_6.r.r suffix1976 = some suffix1977 := by decide +kernel

private theorem ok_root_2_11_6_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_11.l.r T5_6.r.l suffix1977 = some suffix2010 := by decide +kernel

private theorem ok_root_2_11_6_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_11.l.r T5_6.r.r suffix2010 = some suffix2042 := by decide +kernel

private theorem ok_root_2_11_6_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_11.l.l T5_6.r.l suffix2042 = some suffix2043 := by decide +kernel

private theorem ok_root_2_11_6_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_11.l.l T5_6.r.r suffix2043 = some suffix2044 := by decide +kernel

private theorem ok_root_2_11_6_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_11.l.r T5_6.r.l suffix2044 = some suffix2054 := by decide +kernel

private theorem ok_root_2_11_6_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_11.l.r T5_6.r.r suffix2054 = some suffix2062 := by decide +kernel

private theorem ok_root_2_11_6_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_11.l.l T5_6.r.l suffix2062 = some suffix2062 := by decide +kernel

private theorem ok_root_2_11_6_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_11.l.l T5_6.r.r suffix2062 = some suffix2062 := by decide +kernel

private theorem ok_root_2_11_6_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_11.l.r T5_6.r.l suffix2062 = some suffix2063 := by decide +kernel

private theorem ok_root_2_11_6_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_11.l.r T5_6.r.r suffix2063 = some suffix2064 := by decide +kernel

private theorem ok_root_2_11_6_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_11.l.l T5_6.r.l suffix2064 = some suffix2065 := by decide +kernel

private theorem ok_root_2_11_6_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_11.l.l T5_6.r.r suffix2065 = some suffix2066 := by decide +kernel

private theorem ok_root_2_11_6_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_11.l.r T5_6.r.l suffix2066 = some suffix2093 := by decide +kernel

private theorem ok_root_2_11_6_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_11.l.r T5_6.r.r suffix2093 = some suffix2118 := by decide +kernel

private theorem ok_root_2_11_6_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_11.l.l T5_6.r.l suffix2118 = some suffix2119 := by decide +kernel

private theorem ok_root_2_11_6_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_11.l.l T5_6.r.r suffix2119 = some suffix2119 := by decide +kernel

private theorem ok_root_2_11_6_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_11.l.r T5_6.r.l suffix2119 = some suffix2139 := by decide +kernel

private theorem ok_root_2_11_6_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_11.l.r T5_6.r.r suffix2139 = some suffix2155 := by decide +kernel

private theorem ok_root_2_11_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.r T3_2.r T4_11.l T5_6.r suffix1804 = some suffix2155 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_3.r T3_2.r T4_11.l T5_6.r suffix1805 = some suffix2155
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1883)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1817)
            · exact ok_root_2_11_6_b13_b0
            · exact ok_root_2_11_6_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1851)
            · exact ok_root_2_11_6_b13_b2
            · exact ok_root_2_11_6_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1884)
            · exact ok_root_2_11_6_b13_b4
            · exact ok_root_2_11_6_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1886)
            · exact ok_root_2_11_6_b13_b6
            · exact ok_root_2_11_6_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
            · exact ok_root_2_11_6_b13_b8
            · exact ok_root_2_11_6_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1942)
            · exact ok_root_2_11_6_b13_b10
            · exact ok_root_2_11_6_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1976)
            · exact ok_root_2_11_6_b13_b12
            · exact ok_root_2_11_6_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2010)
            · exact ok_root_2_11_6_b13_b14
            · exact ok_root_2_11_6_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2064)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2062)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2043)
            · exact ok_root_2_11_6_b13_b16
            · exact ok_root_2_11_6_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2054)
            · exact ok_root_2_11_6_b13_b18
            · exact ok_root_2_11_6_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2062)
            · exact ok_root_2_11_6_b13_b20
            · exact ok_root_2_11_6_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2063)
            · exact ok_root_2_11_6_b13_b22
            · exact ok_root_2_11_6_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
            · exact ok_root_2_11_6_b13_b24
            · exact ok_root_2_11_6_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2093)
            · exact ok_root_2_11_6_b13_b26
            · exact ok_root_2_11_6_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
            · exact ok_root_2_11_6_b13_b28
            · exact ok_root_2_11_6_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2139)
            · exact ok_root_2_11_6_b13_b30
            · exact ok_root_2_11_6_b13_b31

private theorem ok_root_2_11_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.r T3_2.r T4_11.r T5_6.l suffix2155 = some suffix2238 := by decide +kernel

private theorem ok_root_2_11_6_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_11.r.l T5_6.r.l suffix2239 = some suffix2272 := by decide +kernel

private theorem ok_root_2_11_6_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_11.r.l T5_6.r.r suffix2272 = some suffix2305 := by decide +kernel

private theorem ok_root_2_11_6_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_11.r.r T5_6.r.l suffix2305 = some suffix2337 := by decide +kernel

private theorem ok_root_2_11_6_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_11.r.r T5_6.r.r suffix2337 = some suffix2370 := by decide +kernel

private theorem ok_root_2_11_6_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_11.r.l T5_6.r.l suffix2370 = some suffix2402 := by decide +kernel

private theorem ok_root_2_11_6_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_11.r.l T5_6.r.r suffix2402 = some suffix2435 := by decide +kernel

private theorem ok_root_2_11_6_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_11.r.r T5_6.r.l suffix2435 = some suffix2467 := by decide +kernel

private theorem ok_root_2_11_6_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_11.r.r T5_6.r.r suffix2467 = some suffix2500 := by decide +kernel

private theorem ok_root_2_11_6_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_11.r.l T5_6.r.l suffix2500 = some suffix2533 := by decide +kernel

private theorem ok_root_2_11_6_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_11.r.l T5_6.r.r suffix2533 = some suffix2566 := by decide +kernel

private theorem ok_root_2_11_6_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_11.r.r T5_6.r.l suffix2566 = some suffix2597 := by decide +kernel

private theorem ok_root_2_11_6_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_11.r.r T5_6.r.r suffix2597 = some suffix2630 := by decide +kernel

private theorem ok_root_2_11_6_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_11.r.l T5_6.r.l suffix2630 = some suffix2663 := by decide +kernel

private theorem ok_root_2_11_6_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_11.r.l T5_6.r.r suffix2663 = some suffix2696 := by decide +kernel

private theorem ok_root_2_11_6_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_11.r.r T5_6.r.l suffix2696 = some suffix2729 := by decide +kernel

private theorem ok_root_2_11_6_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_11.r.r T5_6.r.r suffix2729 = some suffix2762 := by decide +kernel

private theorem ok_root_2_11_6_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_11.r.l T5_6.r.l suffix2762 = some suffix2781 := by decide +kernel

private theorem ok_root_2_11_6_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_11.r.l T5_6.r.r suffix2781 = some suffix2806 := by decide +kernel

private theorem ok_root_2_11_6_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_11.r.r T5_6.r.l suffix2806 = some suffix2807 := by decide +kernel

private theorem ok_root_2_11_6_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_11.r.r T5_6.r.r suffix2807 = some suffix2808 := by decide +kernel

private theorem ok_root_2_11_6_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_11.r.l T5_6.r.l suffix2808 = some suffix2809 := by decide +kernel

private theorem ok_root_2_11_6_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_11.r.l T5_6.r.r suffix2809 = some suffix2810 := by decide +kernel

private theorem ok_root_2_11_6_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_11.r.r T5_6.r.l suffix2810 = some suffix2811 := by decide +kernel

private theorem ok_root_2_11_6_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_11.r.r T5_6.r.r suffix2811 = some suffix2812 := by decide +kernel

private theorem ok_root_2_11_6_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_11.r.l T5_6.r.l suffix2812 = some suffix2843 := by decide +kernel

private theorem ok_root_2_11_6_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_11.r.l T5_6.r.r suffix2843 = some suffix2876 := by decide +kernel

private theorem ok_root_2_11_6_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_11.r.r T5_6.r.l suffix2876 = some suffix2893 := by decide +kernel

private theorem ok_root_2_11_6_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_11.r.r T5_6.r.r suffix2893 = some suffix2926 := by decide +kernel

private theorem ok_root_2_11_6_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_11.r.l T5_6.r.l suffix2926 = some suffix2958 := by decide +kernel

private theorem ok_root_2_11_6_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_11.r.l T5_6.r.r suffix2958 = some suffix2991 := by decide +kernel

private theorem ok_root_2_11_6_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_11.r.r T5_6.r.l suffix2991 = some suffix3022 := by decide +kernel

private theorem ok_root_2_11_6_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_11.r.r T5_6.r.r suffix3022 = some suffix3055 := by decide +kernel

private theorem ok_root_2_11_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_3.r T3_2.r T4_11.r T5_6.r suffix2238 = some suffix3055 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_3.r T3_2.r T4_11.r T5_6.r suffix2239 = some suffix3055
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2762)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2500)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
            · exact ok_root_2_11_6_b15_b0
            · exact ok_root_2_11_6_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
            · exact ok_root_2_11_6_b15_b2
            · exact ok_root_2_11_6_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
            · exact ok_root_2_11_6_b15_b4
            · exact ok_root_2_11_6_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2467)
            · exact ok_root_2_11_6_b15_b6
            · exact ok_root_2_11_6_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2533)
            · exact ok_root_2_11_6_b15_b8
            · exact ok_root_2_11_6_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2597)
            · exact ok_root_2_11_6_b15_b10
            · exact ok_root_2_11_6_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2663)
            · exact ok_root_2_11_6_b15_b12
            · exact ok_root_2_11_6_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2729)
            · exact ok_root_2_11_6_b15_b14
            · exact ok_root_2_11_6_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2812)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2808)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2781)
            · exact ok_root_2_11_6_b15_b16
            · exact ok_root_2_11_6_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2807)
            · exact ok_root_2_11_6_b15_b18
            · exact ok_root_2_11_6_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2809)
            · exact ok_root_2_11_6_b15_b20
            · exact ok_root_2_11_6_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2811)
            · exact ok_root_2_11_6_b15_b22
            · exact ok_root_2_11_6_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
            · exact ok_root_2_11_6_b15_b24
            · exact ok_root_2_11_6_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2893)
            · exact ok_root_2_11_6_b15_b26
            · exact ok_root_2_11_6_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
            · exact ok_root_2_11_6_b15_b28
            · exact ok_root_2_11_6_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
            · exact ok_root_2_11_6_b15_b30
            · exact ok_root_2_11_6_b15_b31

private theorem ok_root_2_11_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_3.l T3_2.l T4_11.l T5_6.l suffix3055 = some suffix3055 := by decide +kernel

private theorem ok_root_2_11_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_3.l T3_2.l T4_11.l T5_6.r suffix3055 = some suffix3056 := by decide +kernel

private theorem ok_root_2_11_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_3.l T3_2.l T4_11.r T5_6.l suffix3056 = some suffix3056 := by decide +kernel

private theorem ok_root_2_11_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_3.l T3_2.l T4_11.r T5_6.r suffix3056 = some suffix3057 := by decide +kernel

private theorem ok_root_2_11_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_3.l T3_2.r T4_11.l T5_6.l suffix3057 = some suffix3057 := by decide +kernel

private theorem ok_root_2_11_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_3.l T3_2.r T4_11.l T5_6.r suffix3057 = some suffix3057 := by decide +kernel

private theorem ok_root_2_11_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_3.l T3_2.r T4_11.r T5_6.l suffix3057 = some suffix3057 := by decide +kernel

private theorem ok_root_2_11_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_3.l T3_2.r T4_11.r T5_6.r suffix3057 = some suffix3058 := by decide +kernel

private theorem ok_root_2_11_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_3.r T3_2.l T4_11.l T5_6.l suffix3058 = some suffix3059 := by decide +kernel

private theorem ok_root_2_11_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_3.r T3_2.l T4_11.l T5_6.r suffix3059 = some suffix3062 := by decide +kernel

private theorem ok_root_2_11_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_3.r T3_2.l T4_11.r T5_6.l suffix3062 = some suffix3062 := by decide +kernel

private theorem ok_root_2_11_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_3.r T3_2.l T4_11.r T5_6.r suffix3062 = some suffix3067 := by decide +kernel

private theorem ok_root_2_11_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_3.r T3_2.r T4_11.l T5_6.l suffix3067 = some suffix3069 := by decide +kernel

private theorem ok_root_2_11_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_3.r T3_2.r T4_11.l T5_6.r suffix3069 = some suffix3074 := by decide +kernel

private theorem ok_root_2_11_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_3.r T3_2.r T4_11.r T5_6.l suffix3074 = some suffix3077 := by decide +kernel

private theorem ok_root_2_11_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_3.r T3_2.r T4_11.r T5_6.r suffix3077 = some suffix3090 := by decide +kernel

private theorem ok_root_2_11_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_2.v).add T4_11.v).add T5_6.v) T1_3 T2_3 T3_2 T4_11 T5_6 suffix715 = some suffix3090 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_3 T3_2 T4_11 T5_6 suffix716 = some suffix3090
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix934)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix881)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix723)
            · exact ok_root_2_11_6_b0
            · exact ok_root_2_11_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix817)
            · exact ok_root_2_11_6_b2
            · exact ok_root_2_11_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix884)
            · exact ok_root_2_11_6_b4
            · exact ok_root_2_11_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix897)
            · exact ok_root_2_11_6_b6
            · exact ok_root_2_11_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1663)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1041)
            · exact ok_root_2_11_6_b8
            · exact ok_root_2_11_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1391)
            · exact ok_root_2_11_6_b10
            · exact ok_root_2_11_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
            · exact ok_root_2_11_6_b12
            · exact ok_root_2_11_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
            · exact ok_root_2_11_6_b14
            · exact ok_root_2_11_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3058)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3057)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
            · exact ok_root_2_11_6_b16
            · exact ok_root_2_11_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3056)
            · exact ok_root_2_11_6_b18
            · exact ok_root_2_11_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3057)
            · exact ok_root_2_11_6_b20
            · exact ok_root_2_11_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3057)
            · exact ok_root_2_11_6_b22
            · exact ok_root_2_11_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3067)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3059)
            · exact ok_root_2_11_6_b24
            · exact ok_root_2_11_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3062)
            · exact ok_root_2_11_6_b26
            · exact ok_root_2_11_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3069)
            · exact ok_root_2_11_6_b28
            · exact ok_root_2_11_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3077)
            · exact ok_root_2_11_6_b30
            · exact ok_root_2_11_6_b31

private theorem ok_root_2_11_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.l T4_11.l T5_7.l suffix3091 = some suffix3094 := by decide +kernel

private theorem ok_root_2_11_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.l T4_11.l T5_7.r suffix3094 = some suffix3094 := by decide +kernel

private theorem ok_root_2_11_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.l T4_11.r T5_7.l suffix3094 = some suffix3106 := by decide +kernel

private theorem ok_root_2_11_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.l T4_11.r T5_7.r suffix3106 = some suffix3107 := by decide +kernel

private theorem ok_root_2_11_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.r T4_11.l T5_7.l suffix3107 = some suffix3108 := by decide +kernel

private theorem ok_root_2_11_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.r T4_11.l T5_7.r suffix3108 = some suffix3108 := by decide +kernel

private theorem ok_root_2_11_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_3.l T3_2.r T4_11.r T5_7.l suffix3108 = some suffix3121 := by decide +kernel

private theorem ok_root_2_11_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_3.l T3_2.r T4_11.r T5_7.r suffix3121 = some suffix3122 := by decide +kernel

private theorem ok_root_2_11_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.l T4_11.l T5_7.l suffix3122 = some suffix3134 := by decide +kernel

private theorem ok_root_2_11_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.l T4_11.l T5_7.r suffix3134 = some suffix3135 := by decide +kernel

private theorem ok_root_2_11_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.l T4_11.r T5_7.l suffix3135 = some suffix3238 := by decide +kernel

private theorem ok_root_2_11_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.l T4_11.r T5_7.r suffix3238 = some suffix3239 := by decide +kernel

private theorem ok_root_2_11_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.r T4_11.l T5_7.l suffix3239 = some suffix3252 := by decide +kernel

private theorem ok_root_2_11_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.r T4_11.l T5_7.r suffix3252 = some suffix3253 := by decide +kernel

private theorem ok_root_2_11_7_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_11.r.l T5_7.l.l suffix3254 = some suffix3287 := by decide +kernel

private theorem ok_root_2_11_7_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_11.r.l T5_7.l.r suffix3287 = some suffix3288 := by decide +kernel

private theorem ok_root_2_11_7_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_11.r.r T5_7.l.l suffix3288 = some suffix3321 := by decide +kernel

private theorem ok_root_2_11_7_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.l T4_11.r.r T5_7.l.r suffix3321 = some suffix3322 := by decide +kernel

private theorem ok_root_2_11_7_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_11.r.l T5_7.l.l suffix3322 = some suffix3349 := by decide +kernel

private theorem ok_root_2_11_7_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_11.r.l T5_7.l.r suffix3349 = some suffix3350 := by decide +kernel

private theorem ok_root_2_11_7_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_11.r.r T5_7.l.l suffix3350 = some suffix3383 := by decide +kernel

private theorem ok_root_2_11_7_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_2.r.r T4_11.r.r T5_7.l.r suffix3383 = some suffix3384 := by decide +kernel

private theorem ok_root_2_11_7_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_11.r.l T5_7.l.l suffix3384 = some suffix3417 := by decide +kernel

private theorem ok_root_2_11_7_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_11.r.l T5_7.l.r suffix3417 = some suffix3418 := by decide +kernel

private theorem ok_root_2_11_7_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_11.r.r T5_7.l.l suffix3418 = some suffix3451 := by decide +kernel

private theorem ok_root_2_11_7_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.l T4_11.r.r T5_7.l.r suffix3451 = some suffix3481 := by decide +kernel

private theorem ok_root_2_11_7_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_11.r.l T5_7.l.l suffix3481 = some suffix3514 := by decide +kernel

private theorem ok_root_2_11_7_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_11.r.l T5_7.l.r suffix3514 = some suffix3515 := by decide +kernel

private theorem ok_root_2_11_7_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_11.r.r T5_7.l.l suffix3515 = some suffix3548 := by decide +kernel

private theorem ok_root_2_11_7_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_2.r.r T4_11.r.r T5_7.l.r suffix3548 = some suffix3581 := by decide +kernel

private theorem ok_root_2_11_7_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_11.r.l T5_7.l.l suffix3581 = some suffix3582 := by decide +kernel

private theorem ok_root_2_11_7_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_11.r.l T5_7.l.r suffix3582 = some suffix3583 := by decide +kernel

private theorem ok_root_2_11_7_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_11.r.r T5_7.l.l suffix3583 = some suffix3584 := by decide +kernel

private theorem ok_root_2_11_7_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.l T4_11.r.r T5_7.l.r suffix3584 = some suffix3585 := by decide +kernel

private theorem ok_root_2_11_7_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_11.r.l T5_7.l.l suffix3585 = some suffix3586 := by decide +kernel

private theorem ok_root_2_11_7_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_11.r.l T5_7.l.r suffix3586 = some suffix3587 := by decide +kernel

private theorem ok_root_2_11_7_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_11.r.r T5_7.l.l suffix3587 = some suffix3588 := by decide +kernel

private theorem ok_root_2_11_7_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_2.r.r T4_11.r.r T5_7.l.r suffix3588 = some suffix3589 := by decide +kernel

private theorem ok_root_2_11_7_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_11.r.l T5_7.l.l suffix3589 = some suffix3590 := by decide +kernel

private theorem ok_root_2_11_7_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_11.r.l T5_7.l.r suffix3590 = some suffix3591 := by decide +kernel

private theorem ok_root_2_11_7_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_11.r.r T5_7.l.l suffix3591 = some suffix3621 := by decide +kernel

private theorem ok_root_2_11_7_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.l T4_11.r.r T5_7.l.r suffix3621 = some suffix3622 := by decide +kernel

private theorem ok_root_2_11_7_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_11.r.l T5_7.l.l suffix3622 = some suffix3623 := by decide +kernel

private theorem ok_root_2_11_7_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_11.r.l T5_7.l.r suffix3623 = some suffix3624 := by decide +kernel

private theorem ok_root_2_11_7_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_11.r.r T5_7.l.l suffix3624 = some suffix3657 := by decide +kernel

private theorem ok_root_2_11_7_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_2.r.r T4_11.r.r T5_7.l.r suffix3657 = some suffix3658 := by decide +kernel

private theorem ok_root_2_11_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_3.r T3_2.r T4_11.r T5_7.l suffix3253 = some suffix3658 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_3.r T3_2.r T4_11.r T5_7.l suffix3254 = some suffix3658
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3581)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3384)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3287)
            · exact ok_root_2_11_7_b14_b0
            · exact ok_root_2_11_7_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3321)
            · exact ok_root_2_11_7_b14_b2
            · exact ok_root_2_11_7_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3349)
            · exact ok_root_2_11_7_b14_b4
            · exact ok_root_2_11_7_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3383)
            · exact ok_root_2_11_7_b14_b6
            · exact ok_root_2_11_7_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3417)
            · exact ok_root_2_11_7_b14_b8
            · exact ok_root_2_11_7_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3451)
            · exact ok_root_2_11_7_b14_b10
            · exact ok_root_2_11_7_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3514)
            · exact ok_root_2_11_7_b14_b12
            · exact ok_root_2_11_7_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3548)
            · exact ok_root_2_11_7_b14_b14
            · exact ok_root_2_11_7_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3589)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3585)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3582)
            · exact ok_root_2_11_7_b14_b16
            · exact ok_root_2_11_7_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3584)
            · exact ok_root_2_11_7_b14_b18
            · exact ok_root_2_11_7_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3586)
            · exact ok_root_2_11_7_b14_b20
            · exact ok_root_2_11_7_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3588)
            · exact ok_root_2_11_7_b14_b22
            · exact ok_root_2_11_7_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3622)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3590)
            · exact ok_root_2_11_7_b14_b24
            · exact ok_root_2_11_7_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3621)
            · exact ok_root_2_11_7_b14_b26
            · exact ok_root_2_11_7_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3624)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3623)
            · exact ok_root_2_11_7_b14_b28
            · exact ok_root_2_11_7_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3657)
            · exact ok_root_2_11_7_b14_b30
            · exact ok_root_2_11_7_b14_b31

private theorem ok_root_2_11_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_3.r T3_2.r T4_11.r T5_7.r suffix3658 = some suffix3667 := by decide +kernel

private theorem ok_root_2_11_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.l T4_11.l T5_7.l suffix3667 = some suffix3667 := by decide +kernel

private theorem ok_root_2_11_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.l T4_11.l T5_7.r suffix3667 = some suffix3667 := by decide +kernel

private theorem ok_root_2_11_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.l T4_11.r T5_7.l suffix3667 = some suffix3668 := by decide +kernel

private theorem ok_root_2_11_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.l T4_11.r T5_7.r suffix3668 = some suffix3668 := by decide +kernel

private theorem ok_root_2_11_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.r T4_11.l T5_7.l suffix3668 = some suffix3668 := by decide +kernel

private theorem ok_root_2_11_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.r T4_11.l T5_7.r suffix3668 = some suffix3668 := by decide +kernel

private theorem ok_root_2_11_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_3.r T2_3.l T3_2.r T4_11.r T5_7.l suffix3668 = some suffix3669 := by decide +kernel

private theorem ok_root_2_11_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_3.r T2_3.l T3_2.r T4_11.r T5_7.r suffix3669 = some suffix3669 := by decide +kernel

private theorem ok_root_2_11_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.l T4_11.l T5_7.l suffix3669 = some suffix3670 := by decide +kernel

private theorem ok_root_2_11_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.l T4_11.l T5_7.r suffix3670 = some suffix3670 := by decide +kernel

private theorem ok_root_2_11_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.l T4_11.r T5_7.l suffix3670 = some suffix3673 := by decide +kernel

private theorem ok_root_2_11_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.l T4_11.r T5_7.r suffix3673 = some suffix3673 := by decide +kernel

private theorem ok_root_2_11_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.r T4_11.l T5_7.l suffix3673 = some suffix3674 := by decide +kernel

private theorem ok_root_2_11_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.r T4_11.l T5_7.r suffix3674 = some suffix3674 := by decide +kernel

private theorem ok_root_2_11_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_3.r T2_3.r T3_2.r T4_11.r T5_7.l suffix3674 = some suffix3683 := by decide +kernel

private theorem ok_root_2_11_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_3.r T2_3.r T3_2.r T4_11.r T5_7.r suffix3683 = some suffix3684 := by decide +kernel

private theorem ok_root_2_11_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_2.v).add T4_11.v).add T5_7.v) T1_3 T2_3 T3_2 T4_11 T5_7 suffix3090 = some suffix3684 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_3 T3_2 T4_11 T5_7 suffix3091 = some suffix3684
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3094)
            · exact ok_root_2_11_7_b0
            · exact ok_root_2_11_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3106)
            · exact ok_root_2_11_7_b2
            · exact ok_root_2_11_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3108)
            · exact ok_root_2_11_7_b4
            · exact ok_root_2_11_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3121)
            · exact ok_root_2_11_7_b6
            · exact ok_root_2_11_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3134)
            · exact ok_root_2_11_7_b8
            · exact ok_root_2_11_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3238)
            · exact ok_root_2_11_7_b10
            · exact ok_root_2_11_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
            · exact ok_root_2_11_7_b12
            · exact ok_root_2_11_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3658)
            · exact ok_root_2_11_7_b14
            · exact ok_root_2_11_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
            · exact ok_root_2_11_7_b16
            · exact ok_root_2_11_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
            · exact ok_root_2_11_7_b18
            · exact ok_root_2_11_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
            · exact ok_root_2_11_7_b20
            · exact ok_root_2_11_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
            · exact ok_root_2_11_7_b22
            · exact ok_root_2_11_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_2_11_7_b24
            · exact ok_root_2_11_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
            · exact ok_root_2_11_7_b26
            · exact ok_root_2_11_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3674)
            · exact ok_root_2_11_7_b28
            · exact ok_root_2_11_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3683)
            · exact ok_root_2_11_7_b30
            · exact ok_root_2_11_7_b31

private theorem ok_root_2_11_8 : run_root_2_11 T5_8 suffix3684 = some suffix3685 := by decide +kernel

private theorem ok_root_2_11_9 : run_root_2_11 T5_9 suffix3685 = some suffix3685 := by decide +kernel

private theorem ok_root_2_11_10 : run_root_2_11 T5_10 suffix3685 = some suffix3685 := by decide +kernel

private theorem ok_root_2_11_11 : run_root_2_11 T5_11 suffix3685 = some suffix3685 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix710 = some suffix3685 := by
  have h12 : allH [] run_root_2_11 suffix3685 = some suffix3685 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix83 = some suffix3685 := by
  have h12 : allH [] run_root_2 suffix3685 = some suffix3685 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_3.v).add T3_3.v).add v.v) T1_3 T2_3 T3_3 v L5

private noncomputable def run_root_3_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_3.v).add T4_0.v).add v.v) T1_3 T2_3 T3_3 T4_0 v

private theorem ok_root_3_0_0 : run_root_3_0 T5_0 suffix3685 = some suffix3685 := by decide +kernel

private theorem ok_root_3_0_1 : run_root_3_0 T5_1 suffix3685 = some suffix3685 := by decide +kernel

private theorem ok_root_3_0_2 : run_root_3_0 T5_2 suffix3685 = some suffix3685 := by decide +kernel

private theorem ok_root_3_0_3 : run_root_3_0 T5_3 suffix3685 = some suffix3685 := by decide +kernel

private theorem ok_root_3_0_4 : run_root_3_0 T5_4 suffix3685 = some suffix3685 := by decide +kernel

private theorem ok_root_3_0_5 : run_root_3_0 T5_5 suffix3685 = some suffix3685 := by decide +kernel

private theorem ok_root_3_0_6 : run_root_3_0 T5_6 suffix3685 = some suffix3893 := by decide +kernel

private theorem ok_root_3_0_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.l T3_3.l T4_0.l T5_7.l suffix3894 = some suffix3895 := by decide +kernel

private theorem ok_root_3_0_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.l T3_3.l T4_0.l T5_7.r suffix3895 = some suffix3896 := by decide +kernel

private theorem ok_root_3_0_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.l T3_3.l T4_0.r T5_7.l suffix3896 = some suffix3897 := by decide +kernel

private theorem ok_root_3_0_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.l T3_3.l T4_0.r T5_7.r suffix3897 = some suffix3898 := by decide +kernel

private theorem ok_root_3_0_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.l T3_3.r T4_0.l T5_7.l suffix3898 = some suffix3898 := by decide +kernel

private theorem ok_root_3_0_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.l T3_3.r T4_0.l T5_7.r suffix3898 = some suffix3898 := by decide +kernel

private theorem ok_root_3_0_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.l T3_3.r T4_0.r T5_7.l suffix3898 = some suffix3898 := by decide +kernel

private theorem ok_root_3_0_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.l T3_3.r T4_0.r T5_7.r suffix3898 = some suffix3898 := by decide +kernel

private theorem ok_root_3_0_7_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_3.l.l T4_0.l.l T5_7.l.l suffix3899 = some suffix3900 := by decide +kernel

private theorem ok_root_3_0_7_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_3.l.l T4_0.l.l T5_7.l.r suffix3900 = some suffix3901 := by decide +kernel

private theorem ok_root_3_0_7_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_3.l.l T4_0.l.r T5_7.l.l suffix3901 = some suffix3902 := by decide +kernel

private theorem ok_root_3_0_7_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_3.l.l T4_0.l.r T5_7.l.r suffix3902 = some suffix3903 := by decide +kernel

private theorem ok_root_3_0_7_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_3.l.r T4_0.l.l T5_7.l.l suffix3903 = some suffix3904 := by decide +kernel

private theorem ok_root_3_0_7_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_3.l.r T4_0.l.l T5_7.l.r suffix3904 = some suffix3905 := by decide +kernel

private theorem ok_root_3_0_7_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.l T3_3.l.r T4_0.l.r T5_7.l.l suffix3905 = some suffix3906 := by decide +kernel

private theorem ok_root_3_0_7_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.l T3_3.l.r T4_0.l.r T5_7.l.r suffix3906 = some suffix3907 := by decide +kernel

private theorem ok_root_3_0_7_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_3.l.l T4_0.l.l T5_7.l.l suffix3907 = some suffix3940 := by decide +kernel

private theorem ok_root_3_0_7_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_3.l.l T4_0.l.l T5_7.l.r suffix3940 = some suffix3973 := by decide +kernel

private theorem ok_root_3_0_7_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_3.l.l T4_0.l.r T5_7.l.l suffix3973 = some suffix4006 := by decide +kernel

private theorem ok_root_3_0_7_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_3.l.l T4_0.l.r T5_7.l.r suffix4006 = some suffix4039 := by decide +kernel

private theorem ok_root_3_0_7_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_3.l.r T4_0.l.l T5_7.l.l suffix4039 = some suffix4072 := by decide +kernel

private theorem ok_root_3_0_7_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_3.l.r T4_0.l.l T5_7.l.r suffix4072 = some suffix4103 := by decide +kernel

private theorem ok_root_3_0_7_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_3.r.r T3_3.l.r T4_0.l.r T5_7.l.l suffix4103 = some suffix4136 := by decide +kernel

private theorem ok_root_3_0_7_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_3.r.r T3_3.l.r T4_0.l.r T5_7.l.r suffix4136 = some suffix4169 := by decide +kernel

private theorem ok_root_3_0_7_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_3.l.l T4_0.l.l T5_7.l.l suffix4169 = some suffix4170 := by decide +kernel

private theorem ok_root_3_0_7_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_3.l.l T4_0.l.l T5_7.l.r suffix4170 = some suffix4171 := by decide +kernel

private theorem ok_root_3_0_7_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_3.l.l T4_0.l.r T5_7.l.l suffix4171 = some suffix4172 := by decide +kernel

private theorem ok_root_3_0_7_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_3.l.l T4_0.l.r T5_7.l.r suffix4172 = some suffix4173 := by decide +kernel

private theorem ok_root_3_0_7_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_3.l.r T4_0.l.l T5_7.l.l suffix4173 = some suffix4174 := by decide +kernel

private theorem ok_root_3_0_7_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_3.l.r T4_0.l.l T5_7.l.r suffix4174 = some suffix4174 := by decide +kernel

private theorem ok_root_3_0_7_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.l T3_3.l.r T4_0.l.r T5_7.l.l suffix4174 = some suffix4175 := by decide +kernel

private theorem ok_root_3_0_7_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.l T3_3.l.r T4_0.l.r T5_7.l.r suffix4175 = some suffix4176 := by decide +kernel

private theorem ok_root_3_0_7_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_3.l.l T4_0.l.l T5_7.l.l suffix4176 = some suffix4209 := by decide +kernel

private theorem ok_root_3_0_7_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_3.l.l T4_0.l.l T5_7.l.r suffix4209 = some suffix4210 := by decide +kernel

private theorem ok_root_3_0_7_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_3.l.l T4_0.l.r T5_7.l.l suffix4210 = some suffix4211 := by decide +kernel

private theorem ok_root_3_0_7_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_3.l.l T4_0.l.r T5_7.l.r suffix4211 = some suffix4212 := by decide +kernel

private theorem ok_root_3_0_7_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_3.l.r T4_0.l.l T5_7.l.l suffix4212 = some suffix4213 := by decide +kernel

private theorem ok_root_3_0_7_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_3.l.r T4_0.l.l T5_7.l.r suffix4213 = some suffix4214 := by decide +kernel

private theorem ok_root_3_0_7_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_3.r.r T3_3.l.r T4_0.l.r T5_7.l.l suffix4214 = some suffix4215 := by decide +kernel

private theorem ok_root_3_0_7_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_3.r.r T3_3.l.r T4_0.l.r T5_7.l.r suffix4215 = some suffix4216 := by decide +kernel

private theorem ok_root_3_0_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.r T3_3.l T4_0.l T5_7.l suffix3898 = some suffix4216 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_3.r T3_3.l T4_0.l T5_7.l suffix3899 = some suffix4216
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4169)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3907)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3903)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3900)
            · exact ok_root_3_0_7_b8_b0
            · exact ok_root_3_0_7_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3902)
            · exact ok_root_3_0_7_b8_b2
            · exact ok_root_3_0_7_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3904)
            · exact ok_root_3_0_7_b8_b4
            · exact ok_root_3_0_7_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3906)
            · exact ok_root_3_0_7_b8_b6
            · exact ok_root_3_0_7_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4039)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3940)
            · exact ok_root_3_0_7_b8_b8
            · exact ok_root_3_0_7_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4006)
            · exact ok_root_3_0_7_b8_b10
            · exact ok_root_3_0_7_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4072)
            · exact ok_root_3_0_7_b8_b12
            · exact ok_root_3_0_7_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4136)
            · exact ok_root_3_0_7_b8_b14
            · exact ok_root_3_0_7_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4176)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4173)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4170)
            · exact ok_root_3_0_7_b8_b16
            · exact ok_root_3_0_7_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4172)
            · exact ok_root_3_0_7_b8_b18
            · exact ok_root_3_0_7_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4174)
            · exact ok_root_3_0_7_b8_b20
            · exact ok_root_3_0_7_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
            · exact ok_root_3_0_7_b8_b22
            · exact ok_root_3_0_7_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4209)
            · exact ok_root_3_0_7_b8_b24
            · exact ok_root_3_0_7_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4211)
            · exact ok_root_3_0_7_b8_b26
            · exact ok_root_3_0_7_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4213)
            · exact ok_root_3_0_7_b8_b28
            · exact ok_root_3_0_7_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4215)
            · exact ok_root_3_0_7_b8_b30
            · exact ok_root_3_0_7_b8_b31

private theorem ok_root_3_0_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.r T3_3.l T4_0.l T5_7.r suffix4216 = some suffix4260 := by decide +kernel

private theorem ok_root_3_0_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.r T3_3.l T4_0.r T5_7.l suffix4260 = some suffix4383 := by decide +kernel

private theorem ok_root_3_0_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.r T3_3.l T4_0.r T5_7.r suffix4383 = some suffix4426 := by decide +kernel

private theorem ok_root_3_0_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_3.r T3_3.r T4_0.l T5_7.l suffix4426 = some suffix4462 := by decide +kernel

private theorem ok_root_3_0_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_3.r T3_3.r T4_0.l T5_7.r suffix4462 = some suffix4466 := by decide +kernel

private theorem ok_root_3_0_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_3.r T3_3.r T4_0.r T5_7.l suffix4466 = some suffix4499 := by decide +kernel

private theorem ok_root_3_0_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_3.r T3_3.r T4_0.r T5_7.r suffix4499 = some suffix4506 := by decide +kernel

private theorem ok_root_3_0_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.l T3_3.l T4_0.l T5_7.l suffix4506 = some suffix4506 := by decide +kernel

private theorem ok_root_3_0_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.l T3_3.l T4_0.l T5_7.r suffix4506 = some suffix4506 := by decide +kernel

private theorem ok_root_3_0_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.l T3_3.l T4_0.r T5_7.l suffix4506 = some suffix4506 := by decide +kernel

private theorem ok_root_3_0_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.l T3_3.l T4_0.r T5_7.r suffix4506 = some suffix4506 := by decide +kernel

private theorem ok_root_3_0_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.l T3_3.r T4_0.l T5_7.l suffix4506 = some suffix4506 := by decide +kernel

private theorem ok_root_3_0_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.l T3_3.r T4_0.l T5_7.r suffix4506 = some suffix4506 := by decide +kernel

private theorem ok_root_3_0_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.l T3_3.r T4_0.r T5_7.l suffix4506 = some suffix4506 := by decide +kernel

private theorem ok_root_3_0_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.l T3_3.r T4_0.r T5_7.r suffix4506 = some suffix4506 := by decide +kernel

private theorem ok_root_3_0_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.r T3_3.l T4_0.l T5_7.l suffix4506 = some suffix4515 := by decide +kernel

private theorem ok_root_3_0_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.r T3_3.l T4_0.l T5_7.r suffix4515 = some suffix4516 := by decide +kernel

private theorem ok_root_3_0_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.r T3_3.l T4_0.r T5_7.l suffix4516 = some suffix4517 := by decide +kernel

private theorem ok_root_3_0_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.r T3_3.l T4_0.r T5_7.r suffix4517 = some suffix4518 := by decide +kernel

private theorem ok_root_3_0_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_3.r T3_3.r T4_0.l T5_7.l suffix4518 = some suffix4519 := by decide +kernel

private theorem ok_root_3_0_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_3.r T3_3.r T4_0.l T5_7.r suffix4519 = some suffix4519 := by decide +kernel

private theorem ok_root_3_0_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_3.r T3_3.r T4_0.r T5_7.l suffix4519 = some suffix4520 := by decide +kernel

private theorem ok_root_3_0_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_3.r T3_3.r T4_0.r T5_7.r suffix4520 = some suffix4521 := by decide +kernel

private theorem ok_root_3_0_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_3.v).add T4_0.v).add T5_7.v) T1_3 T2_3 T3_3 T4_0 T5_7 suffix3893 = some suffix4521 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_3 T3_3 T4_0 T5_7 suffix3894 = some suffix4521
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3898)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3898)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3895)
            · exact ok_root_3_0_7_b0
            · exact ok_root_3_0_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3897)
            · exact ok_root_3_0_7_b2
            · exact ok_root_3_0_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3898)
            · exact ok_root_3_0_7_b4
            · exact ok_root_3_0_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3898)
            · exact ok_root_3_0_7_b6
            · exact ok_root_3_0_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4426)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4216)
            · exact ok_root_3_0_7_b8
            · exact ok_root_3_0_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4383)
            · exact ok_root_3_0_7_b10
            · exact ok_root_3_0_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4462)
            · exact ok_root_3_0_7_b12
            · exact ok_root_3_0_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4499)
            · exact ok_root_3_0_7_b14
            · exact ok_root_3_0_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
            · exact ok_root_3_0_7_b16
            · exact ok_root_3_0_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
            · exact ok_root_3_0_7_b18
            · exact ok_root_3_0_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
            · exact ok_root_3_0_7_b20
            · exact ok_root_3_0_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
            · exact ok_root_3_0_7_b22
            · exact ok_root_3_0_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4515)
            · exact ok_root_3_0_7_b24
            · exact ok_root_3_0_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4517)
            · exact ok_root_3_0_7_b26
            · exact ok_root_3_0_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4519)
            · exact ok_root_3_0_7_b28
            · exact ok_root_3_0_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4520)
            · exact ok_root_3_0_7_b30
            · exact ok_root_3_0_7_b31

private theorem ok_root_3_0_8 : run_root_3_0 T5_8 suffix4521 = some suffix4525 := by decide +kernel

private theorem ok_root_3_0_9 : run_root_3_0 T5_9 suffix4525 = some suffix4525 := by decide +kernel

private theorem ok_root_3_0_10 : run_root_3_0 T5_10 suffix4525 = some suffix4525 := by decide +kernel

private theorem ok_root_3_0_11 : run_root_3_0 T5_11 suffix4525 = some suffix4525 := by decide +kernel

private theorem ok_root_3_0 : run_root_3 T4_0 suffix3685 = some suffix4525 := by
  have h12 : allH [] run_root_3_0 suffix4525 = some suffix4525 := rfl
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

private theorem ok_root_3_1 : run_root_3 T4_1 suffix4525 = some suffix4533 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix4533 = some suffix4535 := by decide +kernel

private noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_3.v).add T4_11.v).add v.v) T1_3 T2_3 T3_3 T4_11 v

private theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix4535 = some suffix4535 := by decide +kernel

private theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix4535 = some suffix4535 := by decide +kernel

private theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix4535 = some suffix4535 := by decide +kernel

private theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix4535 = some suffix4535 := by decide +kernel

private theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix4535 = some suffix4535 := by decide +kernel

private theorem ok_root_3_11_5 : run_root_3_11 T5_5 suffix4535 = some suffix4536 := by decide +kernel

private theorem ok_root_3_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.l T3_3.l T4_11.l T5_6.l suffix4537 = some suffix4537 := by decide +kernel

private theorem ok_root_3_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.l T3_3.l T4_11.l T5_6.r suffix4537 = some suffix4537 := by decide +kernel

private theorem ok_root_3_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.l T3_3.l T4_11.r T5_6.l suffix4537 = some suffix4537 := by decide +kernel

private theorem ok_root_3_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_3.l T3_3.l T4_11.r T5_6.r suffix4537 = some suffix4540 := by decide +kernel

private theorem ok_root_3_11_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.l T3_3.r T4_11.l T5_6.l suffix4540 = some suffix4540 := by decide +kernel

private theorem ok_root_3_11_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.l T3_3.r T4_11.l T5_6.r suffix4540 = some suffix4540 := by decide +kernel

private theorem ok_root_3_11_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.l T3_3.r T4_11.r T5_6.l suffix4540 = some suffix4540 := by decide +kernel

private theorem ok_root_3_11_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_3.l T3_3.r T4_11.r T5_6.r suffix4540 = some suffix4540 := by decide +kernel

private theorem ok_root_3_11_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.r T3_3.l T4_11.l T5_6.l suffix4540 = some suffix4545 := by decide +kernel

private theorem ok_root_3_11_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.r T3_3.l T4_11.l T5_6.r suffix4545 = some suffix4554 := by decide +kernel

private theorem ok_root_3_11_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.r T3_3.l T4_11.r T5_6.l suffix4554 = some suffix4564 := by decide +kernel

private theorem ok_root_3_11_6_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.l suffix4565 = some suffix4566 := by decide +kernel

private theorem ok_root_3_11_6_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.r suffix4566 = some suffix4567 := by decide +kernel

private theorem ok_root_3_11_6_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.l suffix4567 = some suffix4568 := by decide +kernel

private theorem ok_root_3_11_6_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.r suffix4568 = some suffix4569 := by decide +kernel

private theorem ok_root_3_11_6_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.l suffix4569 = some suffix4570 := by decide +kernel

private theorem ok_root_3_11_6_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.r suffix4570 = some suffix4571 := by decide +kernel

private theorem ok_root_3_11_6_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.l suffix4571 = some suffix4572 := by decide +kernel

private theorem ok_root_3_11_6_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.r suffix4572 = some suffix4573 := by decide +kernel

private theorem ok_root_3_11_6_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.l suffix4573 = some suffix4606 := by decide +kernel

private theorem ok_root_3_11_6_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.r suffix4606 = some suffix4639 := by decide +kernel

private theorem ok_root_3_11_6_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.l suffix4639 = some suffix4672 := by decide +kernel

private theorem ok_root_3_11_6_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.r suffix4672 = some suffix4705 := by decide +kernel

private theorem ok_root_3_11_6_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.l suffix4705 = some suffix4706 := by decide +kernel

private theorem ok_root_3_11_6_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.r suffix4706 = some suffix4707 := by decide +kernel

private theorem ok_root_3_11_6_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.l suffix4707 = some suffix4708 := by decide +kernel

private theorem ok_root_3_11_6_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.r suffix4708 = some suffix4739 := by decide +kernel

private theorem ok_root_3_11_6_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.l suffix4739 = some suffix4740 := by decide +kernel

private theorem ok_root_3_11_6_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.r suffix4740 = some suffix4741 := by decide +kernel

private theorem ok_root_3_11_6_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.l suffix4741 = some suffix4742 := by decide +kernel

private theorem ok_root_3_11_6_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.r suffix4742 = some suffix4743 := by decide +kernel

private theorem ok_root_3_11_6_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.l suffix4743 = some suffix4743 := by decide +kernel

private theorem ok_root_3_11_6_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.r suffix4743 = some suffix4743 := by decide +kernel

private theorem ok_root_3_11_6_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.l suffix4743 = some suffix4743 := by decide +kernel

private theorem ok_root_3_11_6_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.r suffix4743 = some suffix4743 := by decide +kernel

private theorem ok_root_3_11_6_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.l suffix4743 = some suffix4763 := by decide +kernel

private theorem ok_root_3_11_6_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.r suffix4763 = some suffix4764 := by decide +kernel

private theorem ok_root_3_11_6_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.l suffix4764 = some suffix4787 := by decide +kernel

private theorem ok_root_3_11_6_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.r suffix4787 = some suffix4820 := by decide +kernel

private theorem ok_root_3_11_6_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.l suffix4820 = some suffix4821 := by decide +kernel

private theorem ok_root_3_11_6_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.r suffix4821 = some suffix4822 := by decide +kernel

private theorem ok_root_3_11_6_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.l suffix4822 = some suffix4823 := by decide +kernel

private theorem ok_root_3_11_6_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.r suffix4823 = some suffix4824 := by decide +kernel

private theorem ok_root_3_11_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_3.r T3_3.l T4_11.r T5_6.r suffix4564 = some suffix4824 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_3.r T3_3.l T4_11.r T5_6.r suffix4565 = some suffix4824
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4739)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4573)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4566)
            · exact ok_root_3_11_6_b11_b0
            · exact ok_root_3_11_6_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
            · exact ok_root_3_11_6_b11_b2
            · exact ok_root_3_11_6_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4570)
            · exact ok_root_3_11_6_b11_b4
            · exact ok_root_3_11_6_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4572)
            · exact ok_root_3_11_6_b11_b6
            · exact ok_root_3_11_6_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4705)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4606)
            · exact ok_root_3_11_6_b11_b8
            · exact ok_root_3_11_6_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4672)
            · exact ok_root_3_11_6_b11_b10
            · exact ok_root_3_11_6_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4706)
            · exact ok_root_3_11_6_b11_b12
            · exact ok_root_3_11_6_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4708)
            · exact ok_root_3_11_6_b11_b14
            · exact ok_root_3_11_6_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4743)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4740)
            · exact ok_root_3_11_6_b11_b16
            · exact ok_root_3_11_6_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4742)
            · exact ok_root_3_11_6_b11_b18
            · exact ok_root_3_11_6_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4743)
            · exact ok_root_3_11_6_b11_b20
            · exact ok_root_3_11_6_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4743)
            · exact ok_root_3_11_6_b11_b22
            · exact ok_root_3_11_6_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4820)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4763)
            · exact ok_root_3_11_6_b11_b24
            · exact ok_root_3_11_6_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4787)
            · exact ok_root_3_11_6_b11_b26
            · exact ok_root_3_11_6_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4821)
            · exact ok_root_3_11_6_b11_b28
            · exact ok_root_3_11_6_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4823)
            · exact ok_root_3_11_6_b11_b30
            · exact ok_root_3_11_6_b11_b31

private theorem ok_root_3_11_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.r T3_3.r T4_11.l T5_6.l suffix4824 = some suffix4824 := by decide +kernel

private theorem ok_root_3_11_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.r T3_3.r T4_11.l T5_6.r suffix4824 = some suffix4824 := by decide +kernel

private theorem ok_root_3_11_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.r T3_3.r T4_11.r T5_6.l suffix4824 = some suffix4825 := by decide +kernel

private theorem ok_root_3_11_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_3.r T3_3.r T4_11.r T5_6.r suffix4825 = some suffix4829 := by decide +kernel

private theorem ok_root_3_11_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_3.l T3_3.l T4_11.l T5_6.l suffix4829 = some suffix4829 := by decide +kernel

private theorem ok_root_3_11_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_3.l T3_3.l T4_11.l T5_6.r suffix4829 = some suffix4829 := by decide +kernel

private theorem ok_root_3_11_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_3.l T3_3.l T4_11.r T5_6.l suffix4829 = some suffix4829 := by decide +kernel

private theorem ok_root_3_11_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_3.l T3_3.l T4_11.r T5_6.r suffix4829 = some suffix4829 := by decide +kernel

private theorem ok_root_3_11_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_3.l T3_3.r T4_11.l T5_6.l suffix4829 = some suffix4829 := by decide +kernel

private theorem ok_root_3_11_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_3.l T3_3.r T4_11.l T5_6.r suffix4829 = some suffix4829 := by decide +kernel

private theorem ok_root_3_11_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_3.l T3_3.r T4_11.r T5_6.l suffix4829 = some suffix4829 := by decide +kernel

private theorem ok_root_3_11_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_3.l T3_3.r T4_11.r T5_6.r suffix4829 = some suffix4829 := by decide +kernel

private theorem ok_root_3_11_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_3.r T3_3.l T4_11.l T5_6.l suffix4829 = some suffix4829 := by decide +kernel

private theorem ok_root_3_11_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_3.r T3_3.l T4_11.l T5_6.r suffix4829 = some suffix4830 := by decide +kernel

private theorem ok_root_3_11_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_3.r T3_3.l T4_11.r T5_6.l suffix4830 = some suffix4831 := by decide +kernel

private theorem ok_root_3_11_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_3.r T3_3.l T4_11.r T5_6.r suffix4831 = some suffix4837 := by decide +kernel

private theorem ok_root_3_11_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_3.r T3_3.r T4_11.l T5_6.l suffix4837 = some suffix4837 := by decide +kernel

private theorem ok_root_3_11_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_3.r T3_3.r T4_11.l T5_6.r suffix4837 = some suffix4837 := by decide +kernel

private theorem ok_root_3_11_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_3.r T3_3.r T4_11.r T5_6.l suffix4837 = some suffix4837 := by decide +kernel

private theorem ok_root_3_11_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_3.r T3_3.r T4_11.r T5_6.r suffix4837 = some suffix4837 := by decide +kernel

private theorem ok_root_3_11_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_3.v).add T4_11.v).add T5_6.v) T1_3 T2_3 T3_3 T4_11 T5_6 suffix4536 = some suffix4837 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_3 T3_3 T4_11 T5_6 suffix4537 = some suffix4837
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4540)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4540)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4537)
            · exact ok_root_3_11_6_b0
            · exact ok_root_3_11_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4537)
            · exact ok_root_3_11_6_b2
            · exact ok_root_3_11_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4540)
            · exact ok_root_3_11_6_b4
            · exact ok_root_3_11_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4540)
            · exact ok_root_3_11_6_b6
            · exact ok_root_3_11_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4824)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4545)
            · exact ok_root_3_11_6_b8
            · exact ok_root_3_11_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4564)
            · exact ok_root_3_11_6_b10
            · exact ok_root_3_11_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4824)
            · exact ok_root_3_11_6_b12
            · exact ok_root_3_11_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4825)
            · exact ok_root_3_11_6_b14
            · exact ok_root_3_11_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
            · exact ok_root_3_11_6_b16
            · exact ok_root_3_11_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
            · exact ok_root_3_11_6_b18
            · exact ok_root_3_11_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
            · exact ok_root_3_11_6_b20
            · exact ok_root_3_11_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
            · exact ok_root_3_11_6_b22
            · exact ok_root_3_11_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4837)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
            · exact ok_root_3_11_6_b24
            · exact ok_root_3_11_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4831)
            · exact ok_root_3_11_6_b26
            · exact ok_root_3_11_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4837)
            · exact ok_root_3_11_6_b28
            · exact ok_root_3_11_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4837)
            · exact ok_root_3_11_6_b30
            · exact ok_root_3_11_6_b31

private theorem ok_root_3_11_7 : run_root_3_11 T5_7 suffix4837 = some suffix4959 := by decide +kernel

private theorem ok_root_3_11_8 : run_root_3_11 T5_8 suffix4959 = some suffix4959 := by decide +kernel

private theorem ok_root_3_11_9 : run_root_3_11 T5_9 suffix4959 = some suffix4959 := by decide +kernel

private theorem ok_root_3_11_10 : run_root_3_11 T5_10 suffix4959 = some suffix4959 := by decide +kernel

private theorem ok_root_3_11_11 : run_root_3_11 T5_11 suffix4959 = some suffix4959 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix4535 = some suffix4959 := by
  have h12 : allH [] run_root_3_11 suffix4959 = some suffix4959 := rfl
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

private theorem ok_root_3 : run_root T3_3 suffix3685 = some suffix4959 := by
  have h12 : allH [] run_root_3 suffix4959 = some suffix4959 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix4959 = some suffix4970 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix4970 = some suffix4975 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4975 = some suffix4999 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4999 = some suffix5160 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix5160 = some suffix5207 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix5207 = some suffix5236 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix5236 = some suffix5326 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix5326 = some suffix5345 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_3.v).add T2_3.v) T1_3 T2_3 L3 L4 L5 suffix0 = some suffix5345 := by
  have h12 : allH [] run_root suffix5345 = some suffix5345 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_3 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_03

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_3_3 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_3 L3 L4 L5 hs_3_3 = true := by
  rw [Replay03_03.original]
  exact Replay03_03.checked
#print axioms sub2_3_3
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_3_3 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
