import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell06_04
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_4.v).add v.v) T1_6 T2_4 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix5 = some suffix16 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_4.v).add T3_2.v).add v.v) T1_6 T2_4 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix16 = some suffix16 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix16 = some suffix16 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix16 = some suffix24 := by decide +kernel

private noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_2.v).add T4_3.v).add v.v) T1_6 T2_4 T3_2 T4_3 v

private theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix24 = some suffix24 := by decide +kernel

private theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix24 = some suffix24 := by decide +kernel

private theorem ok_root_2_3_2 : run_root_2_3 T5_2 suffix24 = some suffix24 := by decide +kernel

private theorem ok_root_2_3_3 : run_root_2_3 T5_3 suffix24 = some suffix24 := by decide +kernel

private theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix24 = some suffix24 := by decide +kernel

private theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix24 = some suffix28 := by decide +kernel

private theorem ok_root_2_3_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_2.l T4_3.l T5_6.l suffix29 = some suffix30 := by decide +kernel

private theorem ok_root_2_3_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_2.l T4_3.l T5_6.r suffix30 = some suffix31 := by decide +kernel

private theorem ok_root_2_3_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_2.l T4_3.r T5_6.l suffix31 = some suffix31 := by decide +kernel

private theorem ok_root_2_3_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_2.l T4_3.r T5_6.r suffix31 = some suffix32 := by decide +kernel

private theorem ok_root_2_3_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_2.r T4_3.l T5_6.l suffix32 = some suffix33 := by decide +kernel

private theorem ok_root_2_3_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_2.r T4_3.l T5_6.r suffix33 = some suffix34 := by decide +kernel

private theorem ok_root_2_3_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_2.r T4_3.r T5_6.l suffix34 = some suffix35 := by decide +kernel

private theorem ok_root_2_3_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_2.r T4_3.r T5_6.r suffix35 = some suffix44 := by decide +kernel

private theorem ok_root_2_3_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_2.l T4_3.l T5_6.l suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_3_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_2.l T4_3.l T5_6.r suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_3_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_2.l T4_3.r T5_6.l suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_3_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_2.l T4_3.r T5_6.r suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_3_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_2.r T4_3.l T5_6.l suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_3_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_2.r T4_3.l T5_6.r suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_3_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_2.r T4_3.r T5_6.l suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_3_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_2.r T4_3.r T5_6.r suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_3_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_2.l T4_3.l T5_6.l suffix44 = some suffix51 := by decide +kernel

private theorem ok_root_2_3_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_2.l T4_3.l T5_6.r suffix51 = some suffix74 := by decide +kernel

private theorem ok_root_2_3_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_2.l T4_3.r T5_6.l suffix74 = some suffix78 := by decide +kernel

private theorem ok_root_2_3_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_2.l T4_3.r T5_6.r suffix78 = some suffix91 := by decide +kernel

private theorem ok_root_2_3_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_2.r T4_3.l T5_6.l suffix91 = some suffix134 := by decide +kernel

private theorem ok_root_2_3_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_2.r T4_3.l T5_6.r suffix134 = some suffix257 := by decide +kernel

private theorem ok_root_2_3_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_2.r T4_3.r T5_6.l suffix257 = some suffix301 := by decide +kernel

private theorem ok_root_2_3_6_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.l suffix302 = some suffix303 := by decide +kernel

private theorem ok_root_2_3_6_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.r suffix303 = some suffix304 := by decide +kernel

private theorem ok_root_2_3_6_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.l suffix304 = some suffix305 := by decide +kernel

private theorem ok_root_2_3_6_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.r suffix305 = some suffix306 := by decide +kernel

private theorem ok_root_2_3_6_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.l suffix306 = some suffix307 := by decide +kernel

private theorem ok_root_2_3_6_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.r suffix307 = some suffix308 := by decide +kernel

private theorem ok_root_2_3_6_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.l suffix308 = some suffix309 := by decide +kernel

private theorem ok_root_2_3_6_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.r suffix309 = some suffix342 := by decide +kernel

private theorem ok_root_2_3_6_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.l suffix342 = some suffix343 := by decide +kernel

private theorem ok_root_2_3_6_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.r suffix343 = some suffix344 := by decide +kernel

private theorem ok_root_2_3_6_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.l suffix344 = some suffix344 := by decide +kernel

private theorem ok_root_2_3_6_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.r suffix344 = some suffix345 := by decide +kernel

private theorem ok_root_2_3_6_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.l suffix345 = some suffix346 := by decide +kernel

private theorem ok_root_2_3_6_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.r suffix346 = some suffix347 := by decide +kernel

private theorem ok_root_2_3_6_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.l suffix347 = some suffix348 := by decide +kernel

private theorem ok_root_2_3_6_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.r suffix348 = some suffix349 := by decide +kernel

private theorem ok_root_2_3_6_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.l suffix349 = some suffix382 := by decide +kernel

private theorem ok_root_2_3_6_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.r suffix382 = some suffix415 := by decide +kernel

private theorem ok_root_2_3_6_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.l suffix415 = some suffix446 := by decide +kernel

private theorem ok_root_2_3_6_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.r suffix446 = some suffix479 := by decide +kernel

private theorem ok_root_2_3_6_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.l suffix479 = some suffix512 := by decide +kernel

private theorem ok_root_2_3_6_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.r suffix512 = some suffix545 := by decide +kernel

private theorem ok_root_2_3_6_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.l suffix545 = some suffix578 := by decide +kernel

private theorem ok_root_2_3_6_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.r suffix578 = some suffix611 := by decide +kernel

private theorem ok_root_2_3_6_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.l suffix611 = some suffix612 := by decide +kernel

private theorem ok_root_2_3_6_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.r suffix612 = some suffix613 := by decide +kernel

private theorem ok_root_2_3_6_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.l suffix613 = some suffix614 := by decide +kernel

private theorem ok_root_2_3_6_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.r suffix614 = some suffix615 := by decide +kernel

private theorem ok_root_2_3_6_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.l suffix615 = some suffix616 := by decide +kernel

private theorem ok_root_2_3_6_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.r suffix616 = some suffix617 := by decide +kernel

private theorem ok_root_2_3_6_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.l suffix617 = some suffix618 := by decide +kernel

private theorem ok_root_2_3_6_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.r suffix618 = some suffix619 := by decide +kernel

private theorem ok_root_2_3_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_2.r T4_3.r T5_6.r suffix301 = some suffix619 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_4.l T3_2.r T4_3.r T5_6.r suffix302 = some suffix619
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix349)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix303)
            · exact ok_root_2_3_6_b23_b0
            · exact ok_root_2_3_6_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
            · exact ok_root_2_3_6_b23_b2
            · exact ok_root_2_3_6_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix307)
            · exact ok_root_2_3_6_b23_b4
            · exact ok_root_2_3_6_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix309)
            · exact ok_root_2_3_6_b23_b6
            · exact ok_root_2_3_6_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
            · exact ok_root_2_3_6_b23_b8
            · exact ok_root_2_3_6_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
            · exact ok_root_2_3_6_b23_b10
            · exact ok_root_2_3_6_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_2_3_6_b23_b12
            · exact ok_root_2_3_6_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_2_3_6_b23_b14
            · exact ok_root_2_3_6_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix382)
            · exact ok_root_2_3_6_b23_b16
            · exact ok_root_2_3_6_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix446)
            · exact ok_root_2_3_6_b23_b18
            · exact ok_root_2_3_6_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
            · exact ok_root_2_3_6_b23_b20
            · exact ok_root_2_3_6_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
            · exact ok_root_2_3_6_b23_b22
            · exact ok_root_2_3_6_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix612)
            · exact ok_root_2_3_6_b23_b24
            · exact ok_root_2_3_6_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
            · exact ok_root_2_3_6_b23_b26
            · exact ok_root_2_3_6_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
            · exact ok_root_2_3_6_b23_b28
            · exact ok_root_2_3_6_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix618)
            · exact ok_root_2_3_6_b23_b30
            · exact ok_root_2_3_6_b23_b31

private theorem ok_root_2_3_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_2.l T4_3.l T5_6.l suffix619 = some suffix619 := by decide +kernel

private theorem ok_root_2_3_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_2.l T4_3.l T5_6.r suffix619 = some suffix619 := by decide +kernel

private theorem ok_root_2_3_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_2.l T4_3.r T5_6.l suffix619 = some suffix619 := by decide +kernel

private theorem ok_root_2_3_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_2.l T4_3.r T5_6.r suffix619 = some suffix619 := by decide +kernel

private theorem ok_root_2_3_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_2.r T4_3.l T5_6.l suffix619 = some suffix620 := by decide +kernel

private theorem ok_root_2_3_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_2.r T4_3.l T5_6.r suffix620 = some suffix621 := by decide +kernel

private theorem ok_root_2_3_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_2.r T4_3.r T5_6.l suffix621 = some suffix622 := by decide +kernel

private theorem ok_root_2_3_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_2.r T4_3.r T5_6.r suffix622 = some suffix623 := by decide +kernel

private theorem ok_root_2_3_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_2.v).add T4_3.v).add T5_6.v) T1_6 T2_4 T3_2 T4_3 T5_6 suffix28 = some suffix623 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_4 T3_2 T4_3 T5_6 suffix29 = some suffix623
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix32)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix31)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix30)
            · exact ok_root_2_3_6_b0
            · exact ok_root_2_3_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix31)
            · exact ok_root_2_3_6_b2
            · exact ok_root_2_3_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix34)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix33)
            · exact ok_root_2_3_6_b4
            · exact ok_root_2_3_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix35)
            · exact ok_root_2_3_6_b6
            · exact ok_root_2_3_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_3_6_b8
            · exact ok_root_2_3_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_3_6_b10
            · exact ok_root_2_3_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_3_6_b12
            · exact ok_root_2_3_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_3_6_b14
            · exact ok_root_2_3_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix91)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix51)
            · exact ok_root_2_3_6_b16
            · exact ok_root_2_3_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix78)
            · exact ok_root_2_3_6_b18
            · exact ok_root_2_3_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
            · exact ok_root_2_3_6_b20
            · exact ok_root_2_3_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix301)
            · exact ok_root_2_3_6_b22
            · exact ok_root_2_3_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_2_3_6_b24
            · exact ok_root_2_3_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_2_3_6_b26
            · exact ok_root_2_3_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix620)
            · exact ok_root_2_3_6_b28
            · exact ok_root_2_3_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
            · exact ok_root_2_3_6_b30
            · exact ok_root_2_3_6_b31

private theorem ok_root_2_3_7 : run_root_2_3 T5_7 suffix623 = some suffix831 := by decide +kernel

private theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix831 = some suffix831 := by decide +kernel

private theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix831 = some suffix831 := by decide +kernel

private theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix831 = some suffix831 := by decide +kernel

private theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix831 = some suffix831 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix24 = some suffix831 := by
  have h12 : allH [] run_root_2_3 suffix831 = some suffix831 := rfl
  have h11 := prepend (f := run_root_2_3) ok_root_2_3_11 h12
  have h10 := prepend (f := run_root_2_3) ok_root_2_3_10 h11
  have h9 := prepend (f := run_root_2_3) ok_root_2_3_9 h10
  have h8 := prepend (f := run_root_2_3) ok_root_2_3_8 h9
  have h7 := prepend (f := run_root_2_3) ok_root_2_3_7 h8
  have h6 := prepend (f := run_root_2_3) ok_root_2_3_6 h7
  have h5 := prepend (f := run_root_2_3) ok_root_2_3_5 h6
  have h4 := prepend (f := run_root_2_3) ok_root_2_3_4 h5
  have h3 := prepend (f := run_root_2_3) ok_root_2_3_3 h4
  have h2 := prepend (f := run_root_2_3) ok_root_2_3_2 h3
  have h1 := prepend (f := run_root_2_3) ok_root_2_3_1 h2
  have h0 := prepend (f := run_root_2_3) ok_root_2_3_0 h1
  exact h0

private noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_2.v).add T4_4.v).add v.v) T1_6 T2_4 T3_2 T4_4 v

private theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix831 = some suffix831 := by decide +kernel

private theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix831 = some suffix831 := by decide +kernel

private theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix831 = some suffix831 := by decide +kernel

private theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix831 = some suffix831 := by decide +kernel

private theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix831 = some suffix831 := by decide +kernel

private theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix831 = some suffix831 := by decide +kernel

private theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix831 = some suffix953 := by decide +kernel

private theorem ok_root_2_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.l T3_2.l T4_4.l T5_7.l suffix954 = some suffix954 := by decide +kernel

private theorem ok_root_2_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.l T3_2.l T4_4.l T5_7.r suffix954 = some suffix954 := by decide +kernel

private theorem ok_root_2_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.l T3_2.l T4_4.r T5_7.l suffix954 = some suffix954 := by decide +kernel

private theorem ok_root_2_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.l T3_2.l T4_4.r T5_7.r suffix954 = some suffix954 := by decide +kernel

private theorem ok_root_2_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.l T3_2.r T4_4.l T5_7.l suffix954 = some suffix960 := by decide +kernel

private theorem ok_root_2_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.l T3_2.r T4_4.l T5_7.r suffix960 = some suffix961 := by decide +kernel

private theorem ok_root_2_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.l T3_2.r T4_4.r T5_7.l suffix961 = some suffix962 := by decide +kernel

private theorem ok_root_2_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.l T3_2.r T4_4.r T5_7.r suffix962 = some suffix962 := by decide +kernel

private theorem ok_root_2_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.r T3_2.l T4_4.l T5_7.l suffix962 = some suffix962 := by decide +kernel

private theorem ok_root_2_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.r T3_2.l T4_4.l T5_7.r suffix962 = some suffix962 := by decide +kernel

private theorem ok_root_2_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.r T3_2.l T4_4.r T5_7.l suffix962 = some suffix962 := by decide +kernel

private theorem ok_root_2_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.r T3_2.l T4_4.r T5_7.r suffix962 = some suffix962 := by decide +kernel

private theorem ok_root_2_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.r T3_2.r T4_4.l T5_7.l suffix962 = some suffix962 := by decide +kernel

private theorem ok_root_2_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.r T3_2.r T4_4.l T5_7.r suffix962 = some suffix962 := by decide +kernel

private theorem ok_root_2_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.r T3_2.r T4_4.r T5_7.l suffix962 = some suffix962 := by decide +kernel

private theorem ok_root_2_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.r T3_2.r T4_4.r T5_7.r suffix962 = some suffix962 := by decide +kernel

private theorem ok_root_2_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.l T3_2.l T4_4.l T5_7.l suffix962 = some suffix966 := by decide +kernel

private theorem ok_root_2_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.l T3_2.l T4_4.l T5_7.r suffix966 = some suffix967 := by decide +kernel

private theorem ok_root_2_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.l T3_2.l T4_4.r T5_7.l suffix967 = some suffix967 := by decide +kernel

private theorem ok_root_2_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.l T3_2.l T4_4.r T5_7.r suffix967 = some suffix967 := by decide +kernel

private theorem ok_root_2_4_7_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.l suffix968 = some suffix969 := by decide +kernel

private theorem ok_root_2_4_7_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.r suffix969 = some suffix970 := by decide +kernel

private theorem ok_root_2_4_7_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.l suffix970 = some suffix971 := by decide +kernel

private theorem ok_root_2_4_7_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.r suffix971 = some suffix972 := by decide +kernel

private theorem ok_root_2_4_7_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.l suffix972 = some suffix1005 := by decide +kernel

private theorem ok_root_2_4_7_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.r suffix1005 = some suffix1028 := by decide +kernel

private theorem ok_root_2_4_7_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.l suffix1028 = some suffix1051 := by decide +kernel

private theorem ok_root_2_4_7_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.r suffix1051 = some suffix1071 := by decide +kernel

private theorem ok_root_2_4_7_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.l suffix1071 = some suffix1071 := by decide +kernel

private theorem ok_root_2_4_7_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.r suffix1071 = some suffix1071 := by decide +kernel

private theorem ok_root_2_4_7_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.l suffix1071 = some suffix1071 := by decide +kernel

private theorem ok_root_2_4_7_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.r suffix1071 = some suffix1071 := by decide +kernel

private theorem ok_root_2_4_7_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.l suffix1071 = some suffix1072 := by decide +kernel

private theorem ok_root_2_4_7_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.r suffix1072 = some suffix1073 := by decide +kernel

private theorem ok_root_2_4_7_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.l suffix1073 = some suffix1074 := by decide +kernel

private theorem ok_root_2_4_7_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.r suffix1074 = some suffix1075 := by decide +kernel

private theorem ok_root_2_4_7_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.l suffix1075 = some suffix1106 := by decide +kernel

private theorem ok_root_2_4_7_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.r suffix1106 = some suffix1107 := by decide +kernel

private theorem ok_root_2_4_7_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.l suffix1107 = some suffix1108 := by decide +kernel

private theorem ok_root_2_4_7_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.r suffix1108 = some suffix1109 := by decide +kernel

private theorem ok_root_2_4_7_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.l suffix1109 = some suffix1142 := by decide +kernel

private theorem ok_root_2_4_7_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.r suffix1142 = some suffix1175 := by decide +kernel

private theorem ok_root_2_4_7_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.l suffix1175 = some suffix1208 := by decide +kernel

private theorem ok_root_2_4_7_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.r suffix1208 = some suffix1241 := by decide +kernel

private theorem ok_root_2_4_7_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.l suffix1241 = some suffix1242 := by decide +kernel

private theorem ok_root_2_4_7_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.r suffix1242 = some suffix1243 := by decide +kernel

private theorem ok_root_2_4_7_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.l suffix1243 = some suffix1244 := by decide +kernel

private theorem ok_root_2_4_7_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.r suffix1244 = some suffix1245 := by decide +kernel

private theorem ok_root_2_4_7_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.l suffix1245 = some suffix1246 := by decide +kernel

private theorem ok_root_2_4_7_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.r suffix1246 = some suffix1247 := by decide +kernel

private theorem ok_root_2_4_7_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.l suffix1247 = some suffix1248 := by decide +kernel

private theorem ok_root_2_4_7_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.r suffix1248 = some suffix1249 := by decide +kernel

private theorem ok_root_2_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.l T3_2.r T4_4.l T5_7.l suffix967 = some suffix1249 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_4.l T3_2.r T4_4.l T5_7.l suffix968 = some suffix1249
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1075)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix972)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix969)
            · exact ok_root_2_4_7_b20_b0
            · exact ok_root_2_4_7_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
            · exact ok_root_2_4_7_b20_b2
            · exact ok_root_2_4_7_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1005)
            · exact ok_root_2_4_7_b20_b4
            · exact ok_root_2_4_7_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_2_4_7_b20_b6
            · exact ok_root_2_4_7_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_2_4_7_b20_b8
            · exact ok_root_2_4_7_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_2_4_7_b20_b10
            · exact ok_root_2_4_7_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
            · exact ok_root_2_4_7_b20_b12
            · exact ok_root_2_4_7_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1074)
            · exact ok_root_2_4_7_b20_b14
            · exact ok_root_2_4_7_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1241)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_2_4_7_b20_b16
            · exact ok_root_2_4_7_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
            · exact ok_root_2_4_7_b20_b18
            · exact ok_root_2_4_7_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_2_4_7_b20_b20
            · exact ok_root_2_4_7_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
            · exact ok_root_2_4_7_b20_b22
            · exact ok_root_2_4_7_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1242)
            · exact ok_root_2_4_7_b20_b24
            · exact ok_root_2_4_7_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
            · exact ok_root_2_4_7_b20_b26
            · exact ok_root_2_4_7_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
            · exact ok_root_2_4_7_b20_b28
            · exact ok_root_2_4_7_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
            · exact ok_root_2_4_7_b20_b30
            · exact ok_root_2_4_7_b20_b31

private theorem ok_root_2_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.l T3_2.r T4_4.l T5_7.r suffix1249 = some suffix1259 := by decide +kernel

private theorem ok_root_2_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.l T3_2.r T4_4.r T5_7.l suffix1259 = some suffix1268 := by decide +kernel

private theorem ok_root_2_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.l T3_2.r T4_4.r T5_7.r suffix1268 = some suffix1273 := by decide +kernel

private theorem ok_root_2_4_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.r T3_2.l T4_4.l T5_7.l suffix1273 = some suffix1273 := by decide +kernel

private theorem ok_root_2_4_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.r T3_2.l T4_4.l T5_7.r suffix1273 = some suffix1273 := by decide +kernel

private theorem ok_root_2_4_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.r T3_2.l T4_4.r T5_7.l suffix1273 = some suffix1273 := by decide +kernel

private theorem ok_root_2_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.r T3_2.l T4_4.r T5_7.r suffix1273 = some suffix1273 := by decide +kernel

private theorem ok_root_2_4_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.r T3_2.r T4_4.l T5_7.l suffix1273 = some suffix1276 := by decide +kernel

private theorem ok_root_2_4_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.r T3_2.r T4_4.l T5_7.r suffix1276 = some suffix1276 := by decide +kernel

private theorem ok_root_2_4_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.r T3_2.r T4_4.r T5_7.l suffix1276 = some suffix1276 := by decide +kernel

private theorem ok_root_2_4_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.r T3_2.r T4_4.r T5_7.r suffix1276 = some suffix1276 := by decide +kernel

private theorem ok_root_2_4_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_2.v).add T4_4.v).add T5_7.v) T1_6 T2_4 T3_2 T4_4 T5_7 suffix953 = some suffix1276 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_4 T3_2 T4_4 T5_7 suffix954 = some suffix1276
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
            · exact ok_root_2_4_7_b0
            · exact ok_root_2_4_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
            · exact ok_root_2_4_7_b2
            · exact ok_root_2_4_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix960)
            · exact ok_root_2_4_7_b4
            · exact ok_root_2_4_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_2_4_7_b6
            · exact ok_root_2_4_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_2_4_7_b8
            · exact ok_root_2_4_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_2_4_7_b10
            · exact ok_root_2_4_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_2_4_7_b12
            · exact ok_root_2_4_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_2_4_7_b14
            · exact ok_root_2_4_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
            · exact ok_root_2_4_7_b16
            · exact ok_root_2_4_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
            · exact ok_root_2_4_7_b18
            · exact ok_root_2_4_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1249)
            · exact ok_root_2_4_7_b20
            · exact ok_root_2_4_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
            · exact ok_root_2_4_7_b22
            · exact ok_root_2_4_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
            · exact ok_root_2_4_7_b24
            · exact ok_root_2_4_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
            · exact ok_root_2_4_7_b26
            · exact ok_root_2_4_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
            · exact ok_root_2_4_7_b28
            · exact ok_root_2_4_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
            · exact ok_root_2_4_7_b30
            · exact ok_root_2_4_7_b31

private theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix1276 = some suffix1277 := by decide +kernel

private theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix1277 = some suffix1277 := by decide +kernel

private theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix1277 = some suffix1277 := by decide +kernel

private theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix1277 = some suffix1277 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix831 = some suffix1277 := by
  have h12 : allH [] run_root_2_4 suffix1277 = some suffix1277 := rfl
  have h11 := prepend (f := run_root_2_4) ok_root_2_4_11 h12
  have h10 := prepend (f := run_root_2_4) ok_root_2_4_10 h11
  have h9 := prepend (f := run_root_2_4) ok_root_2_4_9 h10
  have h8 := prepend (f := run_root_2_4) ok_root_2_4_8 h9
  have h7 := prepend (f := run_root_2_4) ok_root_2_4_7 h8
  have h6 := prepend (f := run_root_2_4) ok_root_2_4_6 h7
  have h5 := prepend (f := run_root_2_4) ok_root_2_4_5 h6
  have h4 := prepend (f := run_root_2_4) ok_root_2_4_4 h5
  have h3 := prepend (f := run_root_2_4) ok_root_2_4_3 h4
  have h2 := prepend (f := run_root_2_4) ok_root_2_4_2 h3
  have h1 := prepend (f := run_root_2_4) ok_root_2_4_1 h2
  have h0 := prepend (f := run_root_2_4) ok_root_2_4_0 h1
  exact h0

private theorem ok_root_2_5 : run_root_2 T4_5 suffix1277 = some suffix1279 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix1279 = some suffix1279 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix1279 = some suffix1279 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix1279 = some suffix1279 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix1279 = some suffix1279 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1279 = some suffix1279 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1279 = some suffix1279 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix16 = some suffix1279 := by
  have h12 : allH [] run_root_2 suffix1279 = some suffix1279 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add v.v) T1_6 T2_4 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1279 = some suffix1279 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1279 = some suffix1279 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1279 = some suffix1282 := by decide +kernel

private noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add T4_3.v).add v.v) T1_6 T2_4 T3_3 T4_3 v

private theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix1282 = some suffix1282 := by decide +kernel

private theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix1282 = some suffix1282 := by decide +kernel

private theorem ok_root_3_3_2 : run_root_3_3 T5_2 suffix1282 = some suffix1282 := by decide +kernel

private theorem ok_root_3_3_3 : run_root_3_3 T5_3 suffix1282 = some suffix1282 := by decide +kernel

private theorem ok_root_3_3_4 : run_root_3_3 T5_4 suffix1282 = some suffix1282 := by decide +kernel

private theorem ok_root_3_3_5 : run_root_3_3 T5_5 suffix1282 = some suffix1284 := by decide +kernel

private theorem ok_root_3_3_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.l T4_3.l T5_6.l suffix1285 = some suffix1286 := by decide +kernel

private theorem ok_root_3_3_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.l T4_3.l T5_6.r suffix1286 = some suffix1287 := by decide +kernel

private theorem ok_root_3_3_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.l T4_3.r T5_6.l suffix1287 = some suffix1288 := by decide +kernel

private theorem ok_root_3_3_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.l T4_3.r T5_6.r suffix1288 = some suffix1296 := by decide +kernel

private theorem ok_root_3_3_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.r T4_3.l T5_6.l suffix1296 = some suffix1296 := by decide +kernel

private theorem ok_root_3_3_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.r T4_3.l T5_6.r suffix1296 = some suffix1296 := by decide +kernel

private theorem ok_root_3_3_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.r T4_3.r T5_6.l suffix1296 = some suffix1296 := by decide +kernel

private theorem ok_root_3_3_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.r T4_3.r T5_6.r suffix1296 = some suffix1297 := by decide +kernel

private theorem ok_root_3_3_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.l T4_3.l T5_6.l suffix1297 = some suffix1297 := by decide +kernel

private theorem ok_root_3_3_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.l T4_3.l T5_6.r suffix1297 = some suffix1297 := by decide +kernel

private theorem ok_root_3_3_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.l T4_3.r T5_6.l suffix1297 = some suffix1297 := by decide +kernel

private theorem ok_root_3_3_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.l T4_3.r T5_6.r suffix1297 = some suffix1298 := by decide +kernel

private theorem ok_root_3_3_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.r T4_3.l T5_6.l suffix1298 = some suffix1298 := by decide +kernel

private theorem ok_root_3_3_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.r T4_3.l T5_6.r suffix1298 = some suffix1298 := by decide +kernel

private theorem ok_root_3_3_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.r T4_3.r T5_6.l suffix1298 = some suffix1298 := by decide +kernel

private theorem ok_root_3_3_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.r T4_3.r T5_6.r suffix1298 = some suffix1298 := by decide +kernel

private theorem ok_root_3_3_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.l T4_3.l T5_6.l suffix1298 = some suffix1302 := by decide +kernel

private theorem ok_root_3_3_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.l T4_3.l T5_6.r suffix1302 = some suffix1316 := by decide +kernel

private theorem ok_root_3_3_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.l T4_3.r T5_6.l suffix1316 = some suffix1332 := by decide +kernel

private theorem ok_root_3_3_6_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.l suffix1333 = some suffix1334 := by decide +kernel

private theorem ok_root_3_3_6_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.r suffix1334 = some suffix1335 := by decide +kernel

private theorem ok_root_3_3_6_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.l suffix1335 = some suffix1336 := by decide +kernel

private theorem ok_root_3_3_6_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.r suffix1336 = some suffix1369 := by decide +kernel

private theorem ok_root_3_3_6_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.l suffix1369 = some suffix1370 := by decide +kernel

private theorem ok_root_3_3_6_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.r suffix1370 = some suffix1371 := by decide +kernel

private theorem ok_root_3_3_6_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.l suffix1371 = some suffix1372 := by decide +kernel

private theorem ok_root_3_3_6_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.r suffix1372 = some suffix1373 := by decide +kernel

private theorem ok_root_3_3_6_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.l suffix1373 = some suffix1374 := by decide +kernel

private theorem ok_root_3_3_6_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.r suffix1374 = some suffix1375 := by decide +kernel

private theorem ok_root_3_3_6_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.l suffix1375 = some suffix1376 := by decide +kernel

private theorem ok_root_3_3_6_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.r suffix1376 = some suffix1377 := by decide +kernel

private theorem ok_root_3_3_6_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.l suffix1377 = some suffix1378 := by decide +kernel

private theorem ok_root_3_3_6_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.r suffix1378 = some suffix1379 := by decide +kernel

private theorem ok_root_3_3_6_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.l suffix1379 = some suffix1380 := by decide +kernel

private theorem ok_root_3_3_6_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.r suffix1380 = some suffix1381 := by decide +kernel

private theorem ok_root_3_3_6_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.l suffix1381 = some suffix1414 := by decide +kernel

private theorem ok_root_3_3_6_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.r suffix1414 = some suffix1447 := by decide +kernel

private theorem ok_root_3_3_6_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.l suffix1447 = some suffix1480 := by decide +kernel

private theorem ok_root_3_3_6_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.r suffix1480 = some suffix1513 := by decide +kernel

private theorem ok_root_3_3_6_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.l suffix1513 = some suffix1514 := by decide +kernel

private theorem ok_root_3_3_6_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.r suffix1514 = some suffix1515 := by decide +kernel

private theorem ok_root_3_3_6_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.l suffix1515 = some suffix1546 := by decide +kernel

private theorem ok_root_3_3_6_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.r suffix1546 = some suffix1579 := by decide +kernel

private theorem ok_root_3_3_6_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.l suffix1579 = some suffix1604 := by decide +kernel

private theorem ok_root_3_3_6_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.r suffix1604 = some suffix1605 := by decide +kernel

private theorem ok_root_3_3_6_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.l suffix1605 = some suffix1637 := by decide +kernel

private theorem ok_root_3_3_6_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.r suffix1637 = some suffix1670 := by decide +kernel

private theorem ok_root_3_3_6_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.l suffix1670 = some suffix1671 := by decide +kernel

private theorem ok_root_3_3_6_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.r suffix1671 = some suffix1672 := by decide +kernel

private theorem ok_root_3_3_6_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.l suffix1672 = some suffix1673 := by decide +kernel

private theorem ok_root_3_3_6_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.r suffix1673 = some suffix1706 := by decide +kernel

private theorem ok_root_3_3_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.l T4_3.r T5_6.r suffix1332 = some suffix1706 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_4.l T3_3.l T4_3.r T5_6.r suffix1333 = some suffix1706
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1373)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
            · exact ok_root_3_3_6_b19_b0
            · exact ok_root_3_3_6_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1336)
            · exact ok_root_3_3_6_b19_b2
            · exact ok_root_3_3_6_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
            · exact ok_root_3_3_6_b19_b4
            · exact ok_root_3_3_6_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
            · exact ok_root_3_3_6_b19_b6
            · exact ok_root_3_3_6_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
            · exact ok_root_3_3_6_b19_b8
            · exact ok_root_3_3_6_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
            · exact ok_root_3_3_6_b19_b10
            · exact ok_root_3_3_6_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
            · exact ok_root_3_3_6_b19_b12
            · exact ok_root_3_3_6_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
            · exact ok_root_3_3_6_b19_b14
            · exact ok_root_3_3_6_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1579)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1414)
            · exact ok_root_3_3_6_b19_b16
            · exact ok_root_3_3_6_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1480)
            · exact ok_root_3_3_6_b19_b18
            · exact ok_root_3_3_6_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1514)
            · exact ok_root_3_3_6_b19_b20
            · exact ok_root_3_3_6_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1546)
            · exact ok_root_3_3_6_b19_b22
            · exact ok_root_3_3_6_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1604)
            · exact ok_root_3_3_6_b19_b24
            · exact ok_root_3_3_6_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1637)
            · exact ok_root_3_3_6_b19_b26
            · exact ok_root_3_3_6_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_3_3_6_b19_b28
            · exact ok_root_3_3_6_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
            · exact ok_root_3_3_6_b19_b30
            · exact ok_root_3_3_6_b19_b31

private theorem ok_root_3_3_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.r T4_3.l T5_6.l suffix1706 = some suffix1706 := by decide +kernel

private theorem ok_root_3_3_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.r T4_3.l T5_6.r suffix1706 = some suffix1707 := by decide +kernel

private theorem ok_root_3_3_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.r T4_3.r T5_6.l suffix1707 = some suffix1708 := by decide +kernel

private theorem ok_root_3_3_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.r T4_3.r T5_6.r suffix1708 = some suffix1720 := by decide +kernel

private theorem ok_root_3_3_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.l T4_3.l T5_6.l suffix1720 = some suffix1721 := by decide +kernel

private theorem ok_root_3_3_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.l T4_3.l T5_6.r suffix1721 = some suffix1722 := by decide +kernel

private theorem ok_root_3_3_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.l T4_3.r T5_6.l suffix1722 = some suffix1723 := by decide +kernel

private theorem ok_root_3_3_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.l T4_3.r T5_6.r suffix1723 = some suffix1735 := by decide +kernel

private theorem ok_root_3_3_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.r T4_3.l T5_6.l suffix1735 = some suffix1735 := by decide +kernel

private theorem ok_root_3_3_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.r T4_3.l T5_6.r suffix1735 = some suffix1735 := by decide +kernel

private theorem ok_root_3_3_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.r T4_3.r T5_6.l suffix1735 = some suffix1736 := by decide +kernel

private theorem ok_root_3_3_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.r T4_3.r T5_6.r suffix1736 = some suffix1737 := by decide +kernel

private theorem ok_root_3_3_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add T4_3.v).add T5_6.v) T1_6 T2_4 T3_3 T4_3 T5_6 suffix1284 = some suffix1737 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_4 T3_3 T4_3 T5_6 suffix1285 = some suffix1737
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1296)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
            · exact ok_root_3_3_6_b0
            · exact ok_root_3_3_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
            · exact ok_root_3_3_6_b2
            · exact ok_root_3_3_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1296)
            · exact ok_root_3_3_6_b4
            · exact ok_root_3_3_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1296)
            · exact ok_root_3_3_6_b6
            · exact ok_root_3_3_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
            · exact ok_root_3_3_6_b8
            · exact ok_root_3_3_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
            · exact ok_root_3_3_6_b10
            · exact ok_root_3_3_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
            · exact ok_root_3_3_6_b12
            · exact ok_root_3_3_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
            · exact ok_root_3_3_6_b14
            · exact ok_root_3_3_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
            · exact ok_root_3_3_6_b16
            · exact ok_root_3_3_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1332)
            · exact ok_root_3_3_6_b18
            · exact ok_root_3_3_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1706)
            · exact ok_root_3_3_6_b20
            · exact ok_root_3_3_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1708)
            · exact ok_root_3_3_6_b22
            · exact ok_root_3_3_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
            · exact ok_root_3_3_6_b24
            · exact ok_root_3_3_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
            · exact ok_root_3_3_6_b26
            · exact ok_root_3_3_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
            · exact ok_root_3_3_6_b28
            · exact ok_root_3_3_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1736)
            · exact ok_root_3_3_6_b30
            · exact ok_root_3_3_6_b31

private theorem ok_root_3_3_7 : run_root_3_3 T5_7 suffix1737 = some suffix1888 := by decide +kernel

private theorem ok_root_3_3_8 : run_root_3_3 T5_8 suffix1888 = some suffix1889 := by decide +kernel

private theorem ok_root_3_3_9 : run_root_3_3 T5_9 suffix1889 = some suffix1889 := by decide +kernel

private theorem ok_root_3_3_10 : run_root_3_3 T5_10 suffix1889 = some suffix1889 := by decide +kernel

private theorem ok_root_3_3_11 : run_root_3_3 T5_11 suffix1889 = some suffix1889 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix1282 = some suffix1889 := by
  have h12 : allH [] run_root_3_3 suffix1889 = some suffix1889 := rfl
  have h11 := prepend (f := run_root_3_3) ok_root_3_3_11 h12
  have h10 := prepend (f := run_root_3_3) ok_root_3_3_10 h11
  have h9 := prepend (f := run_root_3_3) ok_root_3_3_9 h10
  have h8 := prepend (f := run_root_3_3) ok_root_3_3_8 h9
  have h7 := prepend (f := run_root_3_3) ok_root_3_3_7 h8
  have h6 := prepend (f := run_root_3_3) ok_root_3_3_6 h7
  have h5 := prepend (f := run_root_3_3) ok_root_3_3_5 h6
  have h4 := prepend (f := run_root_3_3) ok_root_3_3_4 h5
  have h3 := prepend (f := run_root_3_3) ok_root_3_3_3 h4
  have h2 := prepend (f := run_root_3_3) ok_root_3_3_2 h3
  have h1 := prepend (f := run_root_3_3) ok_root_3_3_1 h2
  have h0 := prepend (f := run_root_3_3) ok_root_3_3_0 h1
  exact h0

private noncomputable def run_root_3_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add T4_4.v).add v.v) T1_6 T2_4 T3_3 T4_4 v

private theorem ok_root_3_4_0 : run_root_3_4 T5_0 suffix1889 = some suffix1889 := by decide +kernel

private theorem ok_root_3_4_1 : run_root_3_4 T5_1 suffix1889 = some suffix1889 := by decide +kernel

private theorem ok_root_3_4_2 : run_root_3_4 T5_2 suffix1889 = some suffix1889 := by decide +kernel

private theorem ok_root_3_4_3 : run_root_3_4 T5_3 suffix1889 = some suffix1889 := by decide +kernel

private theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix1889 = some suffix1889 := by decide +kernel

private theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix1889 = some suffix1890 := by decide +kernel

private theorem ok_root_3_4_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.l T4_4.l T5_6.l suffix1891 = some suffix1892 := by decide +kernel

private theorem ok_root_3_4_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.l T4_4.l T5_6.r suffix1892 = some suffix1901 := by decide +kernel

private theorem ok_root_3_4_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.l T4_4.r T5_6.l suffix1901 = some suffix1901 := by decide +kernel

private theorem ok_root_3_4_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.l T4_4.r T5_6.r suffix1901 = some suffix1902 := by decide +kernel

private theorem ok_root_3_4_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.r T4_4.l T5_6.l suffix1902 = some suffix1902 := by decide +kernel

private theorem ok_root_3_4_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.r T4_4.l T5_6.r suffix1902 = some suffix1903 := by decide +kernel

private theorem ok_root_3_4_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.r T4_4.r T5_6.l suffix1903 = some suffix1903 := by decide +kernel

private theorem ok_root_3_4_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.r T4_4.r T5_6.r suffix1903 = some suffix1904 := by decide +kernel

private theorem ok_root_3_4_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.l T4_4.l T5_6.l suffix1904 = some suffix1904 := by decide +kernel

private theorem ok_root_3_4_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.l T4_4.l T5_6.r suffix1904 = some suffix1905 := by decide +kernel

private theorem ok_root_3_4_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.l T4_4.r T5_6.l suffix1905 = some suffix1905 := by decide +kernel

private theorem ok_root_3_4_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.l T4_4.r T5_6.r suffix1905 = some suffix1905 := by decide +kernel

private theorem ok_root_3_4_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.r T4_4.l T5_6.l suffix1905 = some suffix1905 := by decide +kernel

private theorem ok_root_3_4_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.r T4_4.l T5_6.r suffix1905 = some suffix1906 := by decide +kernel

private theorem ok_root_3_4_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.r T4_4.r T5_6.l suffix1906 = some suffix1906 := by decide +kernel

private theorem ok_root_3_4_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.r T4_4.r T5_6.r suffix1906 = some suffix1906 := by decide +kernel

private theorem ok_root_3_4_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.l T4_4.l T5_6.l suffix1906 = some suffix1915 := by decide +kernel

private theorem ok_root_3_4_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.l suffix1916 = some suffix1917 := by decide +kernel

private theorem ok_root_3_4_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.r suffix1917 = some suffix1950 := by decide +kernel

private theorem ok_root_3_4_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.l suffix1950 = some suffix1951 := by decide +kernel

private theorem ok_root_3_4_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.r suffix1951 = some suffix1952 := by decide +kernel

private theorem ok_root_3_4_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.l suffix1952 = some suffix1953 := by decide +kernel

private theorem ok_root_3_4_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.r suffix1953 = some suffix1983 := by decide +kernel

private theorem ok_root_3_4_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.l suffix1983 = some suffix1984 := by decide +kernel

private theorem ok_root_3_4_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.r suffix1984 = some suffix1985 := by decide +kernel

private theorem ok_root_3_4_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.l suffix1985 = some suffix1986 := by decide +kernel

private theorem ok_root_3_4_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.r suffix1986 = some suffix1987 := by decide +kernel

private theorem ok_root_3_4_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.l suffix1987 = some suffix1988 := by decide +kernel

private theorem ok_root_3_4_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.r suffix1988 = some suffix1989 := by decide +kernel

private theorem ok_root_3_4_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.l suffix1989 = some suffix1990 := by decide +kernel

private theorem ok_root_3_4_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.r suffix1990 = some suffix1991 := by decide +kernel

private theorem ok_root_3_4_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.l suffix1991 = some suffix1992 := by decide +kernel

private theorem ok_root_3_4_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.r suffix1992 = some suffix1993 := by decide +kernel

private theorem ok_root_3_4_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.l suffix1993 = some suffix2026 := by decide +kernel

private theorem ok_root_3_4_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.r suffix2026 = some suffix2059 := by decide +kernel

private theorem ok_root_3_4_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.l suffix2059 = some suffix2060 := by decide +kernel

private theorem ok_root_3_4_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.r suffix2060 = some suffix2093 := by decide +kernel

private theorem ok_root_3_4_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.l suffix2093 = some suffix2123 := by decide +kernel

private theorem ok_root_3_4_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.r suffix2123 = some suffix2156 := by decide +kernel

private theorem ok_root_3_4_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.l suffix2156 = some suffix2157 := by decide +kernel

private theorem ok_root_3_4_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.r suffix2157 = some suffix2190 := by decide +kernel

private theorem ok_root_3_4_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.l suffix2190 = some suffix2191 := by decide +kernel

private theorem ok_root_3_4_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.r suffix2191 = some suffix2224 := by decide +kernel

private theorem ok_root_3_4_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.l suffix2224 = some suffix2225 := by decide +kernel

private theorem ok_root_3_4_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.r suffix2225 = some suffix2252 := by decide +kernel

private theorem ok_root_3_4_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.l suffix2252 = some suffix2253 := by decide +kernel

private theorem ok_root_3_4_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.r suffix2253 = some suffix2286 := by decide +kernel

private theorem ok_root_3_4_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.l suffix2286 = some suffix2287 := by decide +kernel

private theorem ok_root_3_4_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.r suffix2287 = some suffix2320 := by decide +kernel

private theorem ok_root_3_4_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.l T4_4.l T5_6.r suffix1915 = some suffix2320 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_4.l T3_3.l T4_4.l T5_6.r suffix1916 = some suffix2320
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1993)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1985)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1917)
            · exact ok_root_3_4_6_b17_b0
            · exact ok_root_3_4_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1951)
            · exact ok_root_3_4_6_b17_b2
            · exact ok_root_3_4_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
            · exact ok_root_3_4_6_b17_b4
            · exact ok_root_3_4_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1984)
            · exact ok_root_3_4_6_b17_b6
            · exact ok_root_3_4_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
            · exact ok_root_3_4_6_b17_b8
            · exact ok_root_3_4_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1988)
            · exact ok_root_3_4_6_b17_b10
            · exact ok_root_3_4_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1990)
            · exact ok_root_3_4_6_b17_b12
            · exact ok_root_3_4_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1992)
            · exact ok_root_3_4_6_b17_b14
            · exact ok_root_3_4_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2093)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2026)
            · exact ok_root_3_4_6_b17_b16
            · exact ok_root_3_4_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
            · exact ok_root_3_4_6_b17_b18
            · exact ok_root_3_4_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
            · exact ok_root_3_4_6_b17_b20
            · exact ok_root_3_4_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2157)
            · exact ok_root_3_4_6_b17_b22
            · exact ok_root_3_4_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
            · exact ok_root_3_4_6_b17_b24
            · exact ok_root_3_4_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_3_4_6_b17_b26
            · exact ok_root_3_4_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
            · exact ok_root_3_4_6_b17_b28
            · exact ok_root_3_4_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2287)
            · exact ok_root_3_4_6_b17_b30
            · exact ok_root_3_4_6_b17_b31

private theorem ok_root_3_4_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.l T4_4.r T5_6.l suffix2320 = some suffix2321 := by decide +kernel

private theorem ok_root_3_4_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.l T4_4.r T5_6.r suffix2321 = some suffix2334 := by decide +kernel

private theorem ok_root_3_4_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.r T4_4.l T5_6.l suffix2334 = some suffix2335 := by decide +kernel

private theorem ok_root_3_4_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.r T4_4.l T5_6.r suffix2335 = some suffix2438 := by decide +kernel

private theorem ok_root_3_4_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.r T4_4.r T5_6.l suffix2438 = some suffix2439 := by decide +kernel

private theorem ok_root_3_4_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.r T4_4.r T5_6.r suffix2439 = some suffix2451 := by decide +kernel

private theorem ok_root_3_4_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.l T4_4.l T5_6.l suffix2451 = some suffix2452 := by decide +kernel

private theorem ok_root_3_4_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.l T4_4.l T5_6.r suffix2452 = some suffix2465 := by decide +kernel

private theorem ok_root_3_4_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.l T4_4.r T5_6.l suffix2465 = some suffix2465 := by decide +kernel

private theorem ok_root_3_4_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.l T4_4.r T5_6.r suffix2465 = some suffix2466 := by decide +kernel

private theorem ok_root_3_4_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.r T4_4.l T5_6.l suffix2466 = some suffix2467 := by decide +kernel

private theorem ok_root_3_4_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.r T4_4.l T5_6.r suffix2467 = some suffix2479 := by decide +kernel

private theorem ok_root_3_4_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.r T4_4.r T5_6.l suffix2479 = some suffix2479 := by decide +kernel

private theorem ok_root_3_4_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.r T4_4.r T5_6.r suffix2479 = some suffix2482 := by decide +kernel

private theorem ok_root_3_4_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add T4_4.v).add T5_6.v) T1_6 T2_4 T3_3 T4_4 T5_6 suffix1890 = some suffix2482 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_4 T3_3 T4_4 T5_6 suffix1891 = some suffix2482
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1904)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1892)
            · exact ok_root_3_4_6_b0
            · exact ok_root_3_4_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
            · exact ok_root_3_4_6_b2
            · exact ok_root_3_4_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
            · exact ok_root_3_4_6_b4
            · exact ok_root_3_4_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1903)
            · exact ok_root_3_4_6_b6
            · exact ok_root_3_4_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1904)
            · exact ok_root_3_4_6_b8
            · exact ok_root_3_4_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
            · exact ok_root_3_4_6_b10
            · exact ok_root_3_4_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
            · exact ok_root_3_4_6_b12
            · exact ok_root_3_4_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
            · exact ok_root_3_4_6_b14
            · exact ok_root_3_4_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2451)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1915)
            · exact ok_root_3_4_6_b16
            · exact ok_root_3_4_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2321)
            · exact ok_root_3_4_6_b18
            · exact ok_root_3_4_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2335)
            · exact ok_root_3_4_6_b20
            · exact ok_root_3_4_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2439)
            · exact ok_root_3_4_6_b22
            · exact ok_root_3_4_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2465)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2452)
            · exact ok_root_3_4_6_b24
            · exact ok_root_3_4_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2465)
            · exact ok_root_3_4_6_b26
            · exact ok_root_3_4_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2467)
            · exact ok_root_3_4_6_b28
            · exact ok_root_3_4_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2479)
            · exact ok_root_3_4_6_b30
            · exact ok_root_3_4_6_b31

private theorem ok_root_3_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.l T3_3.l T4_4.l T5_7.l suffix2483 = some suffix2496 := by decide +kernel

private theorem ok_root_3_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.l T3_3.l T4_4.l T5_7.r suffix2496 = some suffix2499 := by decide +kernel

private theorem ok_root_3_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.l T3_3.l T4_4.r T5_7.l suffix2499 = some suffix2504 := by decide +kernel

private theorem ok_root_3_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.l T3_3.l T4_4.r T5_7.r suffix2504 = some suffix2506 := by decide +kernel

private theorem ok_root_3_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.l T3_3.r T4_4.l T5_7.l suffix2506 = some suffix2511 := by decide +kernel

private theorem ok_root_3_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.l T3_3.r T4_4.l T5_7.r suffix2511 = some suffix2511 := by decide +kernel

private theorem ok_root_3_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.l T3_3.r T4_4.r T5_7.l suffix2511 = some suffix2514 := by decide +kernel

private theorem ok_root_3_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.l T3_3.r T4_4.r T5_7.r suffix2514 = some suffix2515 := by decide +kernel

private theorem ok_root_3_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.r T3_3.l T4_4.l T5_7.l suffix2515 = some suffix2516 := by decide +kernel

private theorem ok_root_3_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.r T3_3.l T4_4.l T5_7.r suffix2516 = some suffix2516 := by decide +kernel

private theorem ok_root_3_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.r T3_3.l T4_4.r T5_7.l suffix2516 = some suffix2516 := by decide +kernel

private theorem ok_root_3_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.r T3_3.l T4_4.r T5_7.r suffix2516 = some suffix2516 := by decide +kernel

private theorem ok_root_3_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_4.r T3_3.r T4_4.l T5_7.l suffix2516 = some suffix2517 := by decide +kernel

private theorem ok_root_3_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_4.r T3_3.r T4_4.l T5_7.r suffix2517 = some suffix2517 := by decide +kernel

private theorem ok_root_3_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_4.r T3_3.r T4_4.r T5_7.l suffix2517 = some suffix2518 := by decide +kernel

private theorem ok_root_3_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_4.r T3_3.r T4_4.r T5_7.r suffix2518 = some suffix2518 := by decide +kernel

private theorem ok_root_3_4_7_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.l T5_7.l.l suffix2519 = some suffix2552 := by decide +kernel

private theorem ok_root_3_4_7_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.l T5_7.l.r suffix2552 = some suffix2583 := by decide +kernel

private theorem ok_root_3_4_7_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.r T5_7.l.l suffix2583 = some suffix2616 := by decide +kernel

private theorem ok_root_3_4_7_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.l.r T5_7.l.r suffix2616 = some suffix2648 := by decide +kernel

private theorem ok_root_3_4_7_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.l T5_7.l.l suffix2648 = some suffix2681 := by decide +kernel

private theorem ok_root_3_4_7_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.l T5_7.l.r suffix2681 = some suffix2698 := by decide +kernel

private theorem ok_root_3_4_7_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.r T5_7.l.l suffix2698 = some suffix2731 := by decide +kernel

private theorem ok_root_3_4_7_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.l.r T5_7.l.r suffix2731 = some suffix2762 := by decide +kernel

private theorem ok_root_3_4_7_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.l T5_7.l.l suffix2762 = some suffix2763 := by decide +kernel

private theorem ok_root_3_4_7_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.l T5_7.l.r suffix2763 = some suffix2764 := by decide +kernel

private theorem ok_root_3_4_7_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.r T5_7.l.l suffix2764 = some suffix2765 := by decide +kernel

private theorem ok_root_3_4_7_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.l.r T5_7.l.r suffix2765 = some suffix2766 := by decide +kernel

private theorem ok_root_3_4_7_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.l T5_7.l.l suffix2766 = some suffix2767 := by decide +kernel

private theorem ok_root_3_4_7_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.l T5_7.l.r suffix2767 = some suffix2768 := by decide +kernel

private theorem ok_root_3_4_7_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.r T5_7.l.l suffix2768 = some suffix2793 := by decide +kernel

private theorem ok_root_3_4_7_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.l.r T5_7.l.r suffix2793 = some suffix2812 := by decide +kernel

private theorem ok_root_3_4_7_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.l T5_7.l.l suffix2812 = some suffix2845 := by decide +kernel

private theorem ok_root_3_4_7_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.l T5_7.l.r suffix2845 = some suffix2878 := by decide +kernel

private theorem ok_root_3_4_7_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.r T5_7.l.l suffix2878 = some suffix2911 := by decide +kernel

private theorem ok_root_3_4_7_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.l.r T5_7.l.r suffix2911 = some suffix2944 := by decide +kernel

private theorem ok_root_3_4_7_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.l T5_7.l.l suffix2944 = some suffix2977 := by decide +kernel

private theorem ok_root_3_4_7_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.l T5_7.l.r suffix2977 = some suffix3008 := by decide +kernel

private theorem ok_root_3_4_7_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.r T5_7.l.l suffix3008 = some suffix3041 := by decide +kernel

private theorem ok_root_3_4_7_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.l.r T5_7.l.r suffix3041 = some suffix3074 := by decide +kernel

private theorem ok_root_3_4_7_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.l T5_7.l.l suffix3074 = some suffix3107 := by decide +kernel

private theorem ok_root_3_4_7_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.l T5_7.l.r suffix3107 = some suffix3139 := by decide +kernel

private theorem ok_root_3_4_7_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.r T5_7.l.l suffix3139 = some suffix3172 := by decide +kernel

private theorem ok_root_3_4_7_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.l.r T5_7.l.r suffix3172 = some suffix3204 := by decide +kernel

private theorem ok_root_3_4_7_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.l T5_7.l.l suffix3204 = some suffix3237 := by decide +kernel

private theorem ok_root_3_4_7_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.l T5_7.l.r suffix3237 = some suffix3269 := by decide +kernel

private theorem ok_root_3_4_7_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.r T5_7.l.l suffix3269 = some suffix3302 := by decide +kernel

private theorem ok_root_3_4_7_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.l.r T5_7.l.r suffix3302 = some suffix3335 := by decide +kernel

private theorem ok_root_3_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.l T3_3.l T4_4.l T5_7.l suffix2518 = some suffix3335 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_4.l T3_3.l T4_4.l T5_7.l suffix2519 = some suffix3335
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2812)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2762)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2648)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2552)
            · exact ok_root_3_4_7_b16_b0
            · exact ok_root_3_4_7_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2616)
            · exact ok_root_3_4_7_b16_b2
            · exact ok_root_3_4_7_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
            · exact ok_root_3_4_7_b16_b4
            · exact ok_root_3_4_7_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2731)
            · exact ok_root_3_4_7_b16_b6
            · exact ok_root_3_4_7_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
            · exact ok_root_3_4_7_b16_b8
            · exact ok_root_3_4_7_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2765)
            · exact ok_root_3_4_7_b16_b10
            · exact ok_root_3_4_7_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
            · exact ok_root_3_4_7_b16_b12
            · exact ok_root_3_4_7_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
            · exact ok_root_3_4_7_b16_b14
            · exact ok_root_3_4_7_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3074)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
            · exact ok_root_3_4_7_b16_b16
            · exact ok_root_3_4_7_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2911)
            · exact ok_root_3_4_7_b16_b18
            · exact ok_root_3_4_7_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2977)
            · exact ok_root_3_4_7_b16_b20
            · exact ok_root_3_4_7_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3041)
            · exact ok_root_3_4_7_b16_b22
            · exact ok_root_3_4_7_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3107)
            · exact ok_root_3_4_7_b16_b24
            · exact ok_root_3_4_7_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3172)
            · exact ok_root_3_4_7_b16_b26
            · exact ok_root_3_4_7_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3237)
            · exact ok_root_3_4_7_b16_b28
            · exact ok_root_3_4_7_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3302)
            · exact ok_root_3_4_7_b16_b30
            · exact ok_root_3_4_7_b16_b31

private theorem ok_root_3_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.l T3_3.l T4_4.l T5_7.r suffix3335 = some suffix3418 := by decide +kernel

private theorem ok_root_3_4_7_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.r.l T5_7.l.l suffix3419 = some suffix3435 := by decide +kernel

private theorem ok_root_3_4_7_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.r.l T5_7.l.r suffix3435 = some suffix3455 := by decide +kernel

private theorem ok_root_3_4_7_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.r.r T5_7.l.l suffix3455 = some suffix3455 := by decide +kernel

private theorem ok_root_3_4_7_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_4.r.r T5_7.l.r suffix3455 = some suffix3456 := by decide +kernel

private theorem ok_root_3_4_7_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.r.l T5_7.l.l suffix3456 = some suffix3481 := by decide +kernel

private theorem ok_root_3_4_7_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.r.l T5_7.l.r suffix3481 = some suffix3508 := by decide +kernel

private theorem ok_root_3_4_7_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.r.r T5_7.l.l suffix3508 = some suffix3509 := by decide +kernel

private theorem ok_root_3_4_7_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_4.r.r T5_7.l.r suffix3509 = some suffix3510 := by decide +kernel

private theorem ok_root_3_4_7_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.r.l T5_7.l.l suffix3510 = some suffix3511 := by decide +kernel

private theorem ok_root_3_4_7_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.r.l T5_7.l.r suffix3511 = some suffix3512 := by decide +kernel

private theorem ok_root_3_4_7_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.r.r T5_7.l.l suffix3512 = some suffix3512 := by decide +kernel

private theorem ok_root_3_4_7_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_4.r.r T5_7.l.r suffix3512 = some suffix3512 := by decide +kernel

private theorem ok_root_3_4_7_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.r.l T5_7.l.l suffix3512 = some suffix3513 := by decide +kernel

private theorem ok_root_3_4_7_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.r.l T5_7.l.r suffix3513 = some suffix3523 := by decide +kernel

private theorem ok_root_3_4_7_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.r.r T5_7.l.l suffix3523 = some suffix3524 := by decide +kernel

private theorem ok_root_3_4_7_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_4.r.r T5_7.l.r suffix3524 = some suffix3525 := by decide +kernel

private theorem ok_root_3_4_7_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.r.l T5_7.l.l suffix3525 = some suffix3557 := by decide +kernel

private theorem ok_root_3_4_7_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.r.l T5_7.l.r suffix3557 = some suffix3590 := by decide +kernel

private theorem ok_root_3_4_7_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.r.r T5_7.l.l suffix3590 = some suffix3591 := by decide +kernel

private theorem ok_root_3_4_7_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_4.r.r T5_7.l.r suffix3591 = some suffix3592 := by decide +kernel

private theorem ok_root_3_4_7_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.r.l T5_7.l.l suffix3592 = some suffix3625 := by decide +kernel

private theorem ok_root_3_4_7_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.r.l T5_7.l.r suffix3625 = some suffix3658 := by decide +kernel

private theorem ok_root_3_4_7_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.r.r T5_7.l.l suffix3658 = some suffix3659 := by decide +kernel

private theorem ok_root_3_4_7_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_4.r.r T5_7.l.r suffix3659 = some suffix3680 := by decide +kernel

private theorem ok_root_3_4_7_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.r.l T5_7.l.l suffix3680 = some suffix3681 := by decide +kernel

private theorem ok_root_3_4_7_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.r.l T5_7.l.r suffix3681 = some suffix3682 := by decide +kernel

private theorem ok_root_3_4_7_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.r.r T5_7.l.l suffix3682 = some suffix3683 := by decide +kernel

private theorem ok_root_3_4_7_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_4.r.r T5_7.l.r suffix3683 = some suffix3684 := by decide +kernel

private theorem ok_root_3_4_7_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.r.l T5_7.l.l suffix3684 = some suffix3716 := by decide +kernel

private theorem ok_root_3_4_7_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.r.l T5_7.l.r suffix3716 = some suffix3749 := by decide +kernel

private theorem ok_root_3_4_7_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.r.r T5_7.l.l suffix3749 = some suffix3750 := by decide +kernel

private theorem ok_root_3_4_7_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_4.r.r T5_7.l.r suffix3750 = some suffix3751 := by decide +kernel

private theorem ok_root_3_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.l T3_3.l T4_4.r T5_7.l suffix3418 = some suffix3751 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_4.l T3_3.l T4_4.r T5_7.l suffix3419 = some suffix3751
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3525)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3510)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3456)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3435)
            · exact ok_root_3_4_7_b18_b0
            · exact ok_root_3_4_7_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3455)
            · exact ok_root_3_4_7_b18_b2
            · exact ok_root_3_4_7_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3481)
            · exact ok_root_3_4_7_b18_b4
            · exact ok_root_3_4_7_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3509)
            · exact ok_root_3_4_7_b18_b6
            · exact ok_root_3_4_7_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3512)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3511)
            · exact ok_root_3_4_7_b18_b8
            · exact ok_root_3_4_7_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3512)
            · exact ok_root_3_4_7_b18_b10
            · exact ok_root_3_4_7_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3513)
            · exact ok_root_3_4_7_b18_b12
            · exact ok_root_3_4_7_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3524)
            · exact ok_root_3_4_7_b18_b14
            · exact ok_root_3_4_7_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3680)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3557)
            · exact ok_root_3_4_7_b18_b16
            · exact ok_root_3_4_7_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3591)
            · exact ok_root_3_4_7_b18_b18
            · exact ok_root_3_4_7_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3625)
            · exact ok_root_3_4_7_b18_b20
            · exact ok_root_3_4_7_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3659)
            · exact ok_root_3_4_7_b18_b22
            · exact ok_root_3_4_7_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3684)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3681)
            · exact ok_root_3_4_7_b18_b24
            · exact ok_root_3_4_7_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3683)
            · exact ok_root_3_4_7_b18_b26
            · exact ok_root_3_4_7_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3716)
            · exact ok_root_3_4_7_b18_b28
            · exact ok_root_3_4_7_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3750)
            · exact ok_root_3_4_7_b18_b30
            · exact ok_root_3_4_7_b18_b31

private theorem ok_root_3_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.l T3_3.l T4_4.r T5_7.r suffix3751 = some suffix3890 := by decide +kernel

private theorem ok_root_3_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.l T3_3.r T4_4.l T5_7.l suffix3890 = some suffix4138 := by decide +kernel

private theorem ok_root_3_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.l T3_3.r T4_4.l T5_7.r suffix4138 = some suffix4145 := by decide +kernel

private theorem ok_root_3_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.l T3_3.r T4_4.r T5_7.l suffix4145 = some suffix4383 := by decide +kernel

private theorem ok_root_3_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.l T3_3.r T4_4.r T5_7.r suffix4383 = some suffix4490 := by decide +kernel

private theorem ok_root_3_4_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.r T3_3.l T4_4.l T5_7.l suffix4490 = some suffix4507 := by decide +kernel

private theorem ok_root_3_4_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.r T3_3.l T4_4.l T5_7.r suffix4507 = some suffix4508 := by decide +kernel

private theorem ok_root_3_4_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.r T3_3.l T4_4.r T5_7.l suffix4508 = some suffix4517 := by decide +kernel

private theorem ok_root_3_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.r T3_3.l T4_4.r T5_7.r suffix4517 = some suffix4520 := by decide +kernel

private theorem ok_root_3_4_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_4.r T3_3.r T4_4.l T5_7.l suffix4520 = some suffix4562 := by decide +kernel

private theorem ok_root_3_4_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_4.r T3_3.r T4_4.l T5_7.r suffix4562 = some suffix4566 := by decide +kernel

private theorem ok_root_3_4_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_4.r T3_3.r T4_4.r T5_7.l suffix4566 = some suffix4605 := by decide +kernel

private theorem ok_root_3_4_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_4.r T3_3.r T4_4.r T5_7.r suffix4605 = some suffix4612 := by decide +kernel

private theorem ok_root_3_4_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add T4_4.v).add T5_7.v) T1_6 T2_4 T3_3 T4_4 T5_7 suffix2482 = some suffix4612 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_4 T3_3 T4_4 T5_7 suffix2483 = some suffix4612
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2518)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
            · exact ok_root_3_4_7_b0
            · exact ok_root_3_4_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
            · exact ok_root_3_4_7_b2
            · exact ok_root_3_4_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
            · exact ok_root_3_4_7_b4
            · exact ok_root_3_4_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2514)
            · exact ok_root_3_4_7_b6
            · exact ok_root_3_4_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
            · exact ok_root_3_4_7_b8
            · exact ok_root_3_4_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
            · exact ok_root_3_4_7_b10
            · exact ok_root_3_4_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2517)
            · exact ok_root_3_4_7_b12
            · exact ok_root_3_4_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2518)
            · exact ok_root_3_4_7_b14
            · exact ok_root_3_4_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4490)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3890)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3335)
            · exact ok_root_3_4_7_b16
            · exact ok_root_3_4_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3751)
            · exact ok_root_3_4_7_b18
            · exact ok_root_3_4_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
            · exact ok_root_3_4_7_b20
            · exact ok_root_3_4_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4383)
            · exact ok_root_3_4_7_b22
            · exact ok_root_3_4_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4507)
            · exact ok_root_3_4_7_b24
            · exact ok_root_3_4_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4517)
            · exact ok_root_3_4_7_b26
            · exact ok_root_3_4_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4562)
            · exact ok_root_3_4_7_b28
            · exact ok_root_3_4_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4605)
            · exact ok_root_3_4_7_b30
            · exact ok_root_3_4_7_b31

private theorem ok_root_3_4_8 : run_root_3_4 T5_8 suffix4612 = some suffix4617 := by decide +kernel

private theorem ok_root_3_4_9 : run_root_3_4 T5_9 suffix4617 = some suffix4617 := by decide +kernel

private theorem ok_root_3_4_10 : run_root_3_4 T5_10 suffix4617 = some suffix4617 := by decide +kernel

private theorem ok_root_3_4_11 : run_root_3_4 T5_11 suffix4617 = some suffix4617 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix1889 = some suffix4617 := by
  have h12 : allH [] run_root_3_4 suffix4617 = some suffix4617 := rfl
  have h11 := prepend (f := run_root_3_4) ok_root_3_4_11 h12
  have h10 := prepend (f := run_root_3_4) ok_root_3_4_10 h11
  have h9 := prepend (f := run_root_3_4) ok_root_3_4_9 h10
  have h8 := prepend (f := run_root_3_4) ok_root_3_4_8 h9
  have h7 := prepend (f := run_root_3_4) ok_root_3_4_7 h8
  have h6 := prepend (f := run_root_3_4) ok_root_3_4_6 h7
  have h5 := prepend (f := run_root_3_4) ok_root_3_4_5 h6
  have h4 := prepend (f := run_root_3_4) ok_root_3_4_4 h5
  have h3 := prepend (f := run_root_3_4) ok_root_3_4_3 h4
  have h2 := prepend (f := run_root_3_4) ok_root_3_4_2 h3
  have h1 := prepend (f := run_root_3_4) ok_root_3_4_1 h2
  have h0 := prepend (f := run_root_3_4) ok_root_3_4_0 h1
  exact h0

private theorem ok_root_3_5 : run_root_3 T4_5 suffix4617 = some suffix4645 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix4645 = some suffix4647 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix4647 = some suffix4650 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix4650 = some suffix4652 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix4652 = some suffix4653 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix4653 = some suffix4654 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix4654 = some suffix4654 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1279 = some suffix4654 := by
  have h12 : allH [] run_root_3 suffix4654 = some suffix4654 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix4654 = some suffix4709 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix4709 = some suffix4731 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4731 = some suffix4750 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4750 = some suffix4843 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4843 = some suffix4872 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4872 = some suffix4919 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4919 = some suffix5083 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix5083 = some suffix5107 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_4.v) T1_6 T2_4 L3 L4 L5 suffix0 = some suffix5107 := by
  have h12 : allH [] run_root suffix5107 = some suffix5107 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_04

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_6_4 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_4 L3 L4 L5 hs_6_4 = true := by
  rw [Replay06_04.original]
  exact Replay06_04.checked
#print axioms sub2_6_4
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_6_4 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
