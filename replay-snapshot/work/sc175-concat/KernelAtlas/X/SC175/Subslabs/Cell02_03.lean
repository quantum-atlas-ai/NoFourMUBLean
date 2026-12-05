import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell02_03
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_3.v).add v.v) T1_2 T2_3 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix24 = some suffix240 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_3.v).add T3_2.v).add v.v) T1_2 T2_3 T3_2 v L5

private noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_2.v).add T4_0.v).add v.v) T1_2 T2_3 T3_2 T4_0 v

private theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix240 = some suffix240 := by decide +kernel

private theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix240 = some suffix240 := by decide +kernel

private theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix240 = some suffix240 := by decide +kernel

private theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix240 = some suffix240 := by decide +kernel

private theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix240 = some suffix240 := by decide +kernel

private theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix240 = some suffix241 := by decide +kernel

private theorem ok_root_2_0_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.l T4_0.l T5_6.l suffix242 = some suffix243 := by decide +kernel

private theorem ok_root_2_0_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.l T4_0.l T5_6.r suffix243 = some suffix251 := by decide +kernel

private theorem ok_root_2_0_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.l T4_0.r T5_6.l suffix251 = some suffix251 := by decide +kernel

private theorem ok_root_2_0_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.l T4_0.r T5_6.r suffix251 = some suffix251 := by decide +kernel

private theorem ok_root_2_0_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.r T4_0.l T5_6.l suffix251 = some suffix252 := by decide +kernel

private theorem ok_root_2_0_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.r T4_0.l T5_6.r suffix252 = some suffix269 := by decide +kernel

private theorem ok_root_2_0_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.r T4_0.r T5_6.l suffix269 = some suffix269 := by decide +kernel

private theorem ok_root_2_0_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.r T4_0.r T5_6.r suffix269 = some suffix270 := by decide +kernel

private theorem ok_root_2_0_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.l T4_0.l T5_6.l suffix270 = some suffix270 := by decide +kernel

private theorem ok_root_2_0_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.l T4_0.l T5_6.r suffix270 = some suffix273 := by decide +kernel

private theorem ok_root_2_0_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.l T4_0.r T5_6.l suffix273 = some suffix273 := by decide +kernel

private theorem ok_root_2_0_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.l T4_0.r T5_6.r suffix273 = some suffix273 := by decide +kernel

private theorem ok_root_2_0_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.r T4_0.l T5_6.l suffix273 = some suffix274 := by decide +kernel

private theorem ok_root_2_0_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.r T4_0.l T5_6.r suffix274 = some suffix290 := by decide +kernel

private theorem ok_root_2_0_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.r T4_0.r T5_6.l suffix290 = some suffix290 := by decide +kernel

private theorem ok_root_2_0_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.r T4_0.r T5_6.r suffix290 = some suffix291 := by decide +kernel

private theorem ok_root_2_0_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.l T4_0.l T5_6.l suffix291 = some suffix292 := by decide +kernel

private theorem ok_root_2_0_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.l T4_0.l T5_6.r suffix292 = some suffix305 := by decide +kernel

private theorem ok_root_2_0_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.l T4_0.r T5_6.l suffix305 = some suffix305 := by decide +kernel

private theorem ok_root_2_0_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.l T4_0.r T5_6.r suffix305 = some suffix306 := by decide +kernel

private theorem ok_root_2_0_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.r T4_0.l T5_6.l suffix306 = some suffix307 := by decide +kernel

private theorem ok_root_2_0_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.r T4_0.l T5_6.r suffix307 = some suffix422 := by decide +kernel

private theorem ok_root_2_0_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.r T4_0.r T5_6.l suffix422 = some suffix422 := by decide +kernel

private theorem ok_root_2_0_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.r T4_0.r T5_6.r suffix422 = some suffix423 := by decide +kernel

private theorem ok_root_2_0_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.l T4_0.l T5_6.l suffix423 = some suffix424 := by decide +kernel

private theorem ok_root_2_0_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.l T4_0.l T5_6.r suffix424 = some suffix437 := by decide +kernel

private theorem ok_root_2_0_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.l T4_0.r T5_6.l suffix437 = some suffix437 := by decide +kernel

private theorem ok_root_2_0_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.l T4_0.r T5_6.r suffix437 = some suffix437 := by decide +kernel

private theorem ok_root_2_0_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.r T4_0.l T5_6.l suffix437 = some suffix438 := by decide +kernel

private theorem ok_root_2_0_6_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.l T5_6.r.l suffix439 = some suffix440 := by decide +kernel

private theorem ok_root_2_0_6_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.l T5_6.r.r suffix440 = some suffix473 := by decide +kernel

private theorem ok_root_2_0_6_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.r T5_6.r.l suffix473 = some suffix474 := by decide +kernel

private theorem ok_root_2_0_6_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.r T5_6.r.r suffix474 = some suffix475 := by decide +kernel

private theorem ok_root_2_0_6_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.l T5_6.r.l suffix475 = some suffix476 := by decide +kernel

private theorem ok_root_2_0_6_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.l T5_6.r.r suffix476 = some suffix509 := by decide +kernel

private theorem ok_root_2_0_6_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.r T5_6.r.l suffix509 = some suffix510 := by decide +kernel

private theorem ok_root_2_0_6_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.r T5_6.r.r suffix510 = some suffix511 := by decide +kernel

private theorem ok_root_2_0_6_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.l T5_6.r.l suffix511 = some suffix512 := by decide +kernel

private theorem ok_root_2_0_6_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.l T5_6.r.r suffix512 = some suffix543 := by decide +kernel

private theorem ok_root_2_0_6_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.r T5_6.r.l suffix543 = some suffix543 := by decide +kernel

private theorem ok_root_2_0_6_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.r T5_6.r.r suffix543 = some suffix544 := by decide +kernel

private theorem ok_root_2_0_6_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.l T5_6.r.l suffix544 = some suffix545 := by decide +kernel

private theorem ok_root_2_0_6_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.l T5_6.r.r suffix545 = some suffix578 := by decide +kernel

private theorem ok_root_2_0_6_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.r T5_6.r.l suffix578 = some suffix579 := by decide +kernel

private theorem ok_root_2_0_6_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.r T5_6.r.r suffix579 = some suffix580 := by decide +kernel

private theorem ok_root_2_0_6_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.l T5_6.r.l suffix580 = some suffix581 := by decide +kernel

private theorem ok_root_2_0_6_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.l T5_6.r.r suffix581 = some suffix614 := by decide +kernel

private theorem ok_root_2_0_6_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.r T5_6.r.l suffix614 = some suffix615 := by decide +kernel

private theorem ok_root_2_0_6_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.r T5_6.r.r suffix615 = some suffix616 := by decide +kernel

private theorem ok_root_2_0_6_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.l T5_6.r.l suffix616 = some suffix617 := by decide +kernel

private theorem ok_root_2_0_6_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.l T5_6.r.r suffix617 = some suffix650 := by decide +kernel

private theorem ok_root_2_0_6_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.r T5_6.r.l suffix650 = some suffix651 := by decide +kernel

private theorem ok_root_2_0_6_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.r T5_6.r.r suffix651 = some suffix680 := by decide +kernel

private theorem ok_root_2_0_6_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.l T5_6.r.l suffix680 = some suffix681 := by decide +kernel

private theorem ok_root_2_0_6_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.l T5_6.r.r suffix681 = some suffix714 := by decide +kernel

private theorem ok_root_2_0_6_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.r T5_6.r.l suffix714 = some suffix715 := by decide +kernel

private theorem ok_root_2_0_6_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.r T5_6.r.r suffix715 = some suffix716 := by decide +kernel

private theorem ok_root_2_0_6_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.l T5_6.r.l suffix716 = some suffix717 := by decide +kernel

private theorem ok_root_2_0_6_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.l T5_6.r.r suffix717 = some suffix750 := by decide +kernel

private theorem ok_root_2_0_6_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.r T5_6.r.l suffix750 = some suffix751 := by decide +kernel

private theorem ok_root_2_0_6_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.r T5_6.r.r suffix751 = some suffix784 := by decide +kernel

private theorem ok_root_2_0_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.r T4_0.l T5_6.r suffix438 = some suffix784 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_2.r T4_0.l T5_6.r suffix439 = some suffix784
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix580)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_2_0_6_b29_b0
            · exact ok_root_2_0_6_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix474)
            · exact ok_root_2_0_6_b29_b2
            · exact ok_root_2_0_6_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
            · exact ok_root_2_0_6_b29_b4
            · exact ok_root_2_0_6_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
            · exact ok_root_2_0_6_b29_b6
            · exact ok_root_2_0_6_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
            · exact ok_root_2_0_6_b29_b8
            · exact ok_root_2_0_6_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
            · exact ok_root_2_0_6_b29_b10
            · exact ok_root_2_0_6_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
            · exact ok_root_2_0_6_b29_b12
            · exact ok_root_2_0_6_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix579)
            · exact ok_root_2_0_6_b29_b14
            · exact ok_root_2_0_6_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix581)
            · exact ok_root_2_0_6_b29_b16
            · exact ok_root_2_0_6_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix615)
            · exact ok_root_2_0_6_b29_b18
            · exact ok_root_2_0_6_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
            · exact ok_root_2_0_6_b29_b20
            · exact ok_root_2_0_6_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
            · exact ok_root_2_0_6_b29_b22
            · exact ok_root_2_0_6_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix681)
            · exact ok_root_2_0_6_b29_b24
            · exact ok_root_2_0_6_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
            · exact ok_root_2_0_6_b29_b26
            · exact ok_root_2_0_6_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix750)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix717)
            · exact ok_root_2_0_6_b29_b28
            · exact ok_root_2_0_6_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix751)
            · exact ok_root_2_0_6_b29_b30
            · exact ok_root_2_0_6_b29_b31

private theorem ok_root_2_0_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.r T4_0.r T5_6.l suffix784 = some suffix784 := by decide +kernel

private theorem ok_root_2_0_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.r T4_0.r T5_6.r suffix784 = some suffix789 := by decide +kernel

private theorem ok_root_2_0_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_2.v).add T4_0.v).add T5_6.v) T1_2 T2_3 T3_2 T4_0 T5_6 suffix241 = some suffix789 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_3 T3_2 T4_0 T5_6 suffix242 = some suffix789
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix291)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix270)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
            · exact ok_root_2_0_6_b0
            · exact ok_root_2_0_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
            · exact ok_root_2_0_6_b2
            · exact ok_root_2_0_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix252)
            · exact ok_root_2_0_6_b4
            · exact ok_root_2_0_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix269)
            · exact ok_root_2_0_6_b6
            · exact ok_root_2_0_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix270)
            · exact ok_root_2_0_6_b8
            · exact ok_root_2_0_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix273)
            · exact ok_root_2_0_6_b10
            · exact ok_root_2_0_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix274)
            · exact ok_root_2_0_6_b12
            · exact ok_root_2_0_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix290)
            · exact ok_root_2_0_6_b14
            · exact ok_root_2_0_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix292)
            · exact ok_root_2_0_6_b16
            · exact ok_root_2_0_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
            · exact ok_root_2_0_6_b18
            · exact ok_root_2_0_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix307)
            · exact ok_root_2_0_6_b20
            · exact ok_root_2_0_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
            · exact ok_root_2_0_6_b22
            · exact ok_root_2_0_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix424)
            · exact ok_root_2_0_6_b24
            · exact ok_root_2_0_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
            · exact ok_root_2_0_6_b26
            · exact ok_root_2_0_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix438)
            · exact ok_root_2_0_6_b28
            · exact ok_root_2_0_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix784)
            · exact ok_root_2_0_6_b30
            · exact ok_root_2_0_6_b31

private theorem ok_root_2_0_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.l T4_0.l T5_7.l suffix790 = some suffix801 := by decide +kernel

private theorem ok_root_2_0_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.l T4_0.l T5_7.r suffix801 = some suffix802 := by decide +kernel

private theorem ok_root_2_0_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.l T4_0.r T5_7.l suffix802 = some suffix803 := by decide +kernel

private theorem ok_root_2_0_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.l T4_0.r T5_7.r suffix803 = some suffix803 := by decide +kernel

private theorem ok_root_2_0_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.r T4_0.l T5_7.l suffix803 = some suffix888 := by decide +kernel

private theorem ok_root_2_0_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.r T4_0.l T5_7.r suffix888 = some suffix889 := by decide +kernel

private theorem ok_root_2_0_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.r T4_0.r T5_7.l suffix889 = some suffix892 := by decide +kernel

private theorem ok_root_2_0_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.r T4_0.r T5_7.r suffix892 = some suffix893 := by decide +kernel

private theorem ok_root_2_0_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.l T4_0.l T5_7.l suffix893 = some suffix895 := by decide +kernel

private theorem ok_root_2_0_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.l T4_0.l T5_7.r suffix895 = some suffix895 := by decide +kernel

private theorem ok_root_2_0_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.l T4_0.r T5_7.l suffix895 = some suffix895 := by decide +kernel

private theorem ok_root_2_0_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.l T4_0.r T5_7.r suffix895 = some suffix895 := by decide +kernel

private theorem ok_root_2_0_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.r T4_0.l T5_7.l suffix895 = some suffix972 := by decide +kernel

private theorem ok_root_2_0_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.r T4_0.l T5_7.r suffix972 = some suffix978 := by decide +kernel

private theorem ok_root_2_0_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.r T4_0.r T5_7.l suffix978 = some suffix983 := by decide +kernel

private theorem ok_root_2_0_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.r T4_0.r T5_7.r suffix983 = some suffix984 := by decide +kernel

private theorem ok_root_2_0_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.l T4_0.l T5_7.l suffix984 = some suffix1026 := by decide +kernel

private theorem ok_root_2_0_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.l T4_0.l T5_7.r suffix1026 = some suffix1027 := by decide +kernel

private theorem ok_root_2_0_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.l T4_0.r T5_7.l suffix1027 = some suffix1028 := by decide +kernel

private theorem ok_root_2_0_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.l T4_0.r T5_7.r suffix1028 = some suffix1028 := by decide +kernel

private theorem ok_root_2_0_7_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_0.l.l T5_7.l.l suffix1029 = some suffix1030 := by decide +kernel

private theorem ok_root_2_0_7_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_0.l.l T5_7.l.r suffix1030 = some suffix1031 := by decide +kernel

private theorem ok_root_2_0_7_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_0.l.r T5_7.l.l suffix1031 = some suffix1032 := by decide +kernel

private theorem ok_root_2_0_7_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_0.l.r T5_7.l.r suffix1032 = some suffix1033 := by decide +kernel

private theorem ok_root_2_0_7_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_0.l.l T5_7.l.l suffix1033 = some suffix1034 := by decide +kernel

private theorem ok_root_2_0_7_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_0.l.l T5_7.l.r suffix1034 = some suffix1035 := by decide +kernel

private theorem ok_root_2_0_7_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_0.l.r T5_7.l.l suffix1035 = some suffix1036 := by decide +kernel

private theorem ok_root_2_0_7_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_0.l.r T5_7.l.r suffix1036 = some suffix1037 := by decide +kernel

private theorem ok_root_2_0_7_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_0.l.l T5_7.l.l suffix1037 = some suffix1070 := by decide +kernel

private theorem ok_root_2_0_7_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_0.l.l T5_7.l.r suffix1070 = some suffix1099 := by decide +kernel

private theorem ok_root_2_0_7_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_0.l.r T5_7.l.l suffix1099 = some suffix1116 := by decide +kernel

private theorem ok_root_2_0_7_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_0.l.r T5_7.l.r suffix1116 = some suffix1117 := by decide +kernel

private theorem ok_root_2_0_7_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_0.l.l T5_7.l.l suffix1117 = some suffix1150 := by decide +kernel

private theorem ok_root_2_0_7_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_0.l.l T5_7.l.r suffix1150 = some suffix1177 := by decide +kernel

private theorem ok_root_2_0_7_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_0.l.r T5_7.l.l suffix1177 = some suffix1202 := by decide +kernel

private theorem ok_root_2_0_7_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_0.l.r T5_7.l.r suffix1202 = some suffix1221 := by decide +kernel

private theorem ok_root_2_0_7_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_0.l.l T5_7.l.l suffix1221 = some suffix1222 := by decide +kernel

private theorem ok_root_2_0_7_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_0.l.l T5_7.l.r suffix1222 = some suffix1223 := by decide +kernel

private theorem ok_root_2_0_7_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_0.l.r T5_7.l.l suffix1223 = some suffix1224 := by decide +kernel

private theorem ok_root_2_0_7_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_0.l.r T5_7.l.r suffix1224 = some suffix1224 := by decide +kernel

private theorem ok_root_2_0_7_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_0.l.l T5_7.l.l suffix1224 = some suffix1225 := by decide +kernel

private theorem ok_root_2_0_7_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_0.l.l T5_7.l.r suffix1225 = some suffix1226 := by decide +kernel

private theorem ok_root_2_0_7_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_0.l.r T5_7.l.l suffix1226 = some suffix1227 := by decide +kernel

private theorem ok_root_2_0_7_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_0.l.r T5_7.l.r suffix1227 = some suffix1227 := by decide +kernel

private theorem ok_root_2_0_7_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_0.l.l T5_7.l.l suffix1227 = some suffix1260 := by decide +kernel

private theorem ok_root_2_0_7_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_0.l.l T5_7.l.r suffix1260 = some suffix1284 := by decide +kernel

private theorem ok_root_2_0_7_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_0.l.r T5_7.l.l suffix1284 = some suffix1285 := by decide +kernel

private theorem ok_root_2_0_7_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_0.l.r T5_7.l.r suffix1285 = some suffix1286 := by decide +kernel

private theorem ok_root_2_0_7_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_0.l.l T5_7.l.l suffix1286 = some suffix1319 := by decide +kernel

private theorem ok_root_2_0_7_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_0.l.l T5_7.l.r suffix1319 = some suffix1342 := by decide +kernel

private theorem ok_root_2_0_7_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_0.l.r T5_7.l.l suffix1342 = some suffix1343 := by decide +kernel

private theorem ok_root_2_0_7_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_0.l.r T5_7.l.r suffix1343 = some suffix1344 := by decide +kernel

private theorem ok_root_2_0_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.r T4_0.l T5_7.l suffix1028 = some suffix1344 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.l T3_2.r T4_0.l T5_7.l suffix1029 = some suffix1344
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1037)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
            · exact ok_root_2_0_7_b20_b0
            · exact ok_root_2_0_7_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
            · exact ok_root_2_0_7_b20_b2
            · exact ok_root_2_0_7_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1034)
            · exact ok_root_2_0_7_b20_b4
            · exact ok_root_2_0_7_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1036)
            · exact ok_root_2_0_7_b20_b6
            · exact ok_root_2_0_7_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
            · exact ok_root_2_0_7_b20_b8
            · exact ok_root_2_0_7_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1116)
            · exact ok_root_2_0_7_b20_b10
            · exact ok_root_2_0_7_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
            · exact ok_root_2_0_7_b20_b12
            · exact ok_root_2_0_7_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1202)
            · exact ok_root_2_0_7_b20_b14
            · exact ok_root_2_0_7_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1227)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_2_0_7_b20_b16
            · exact ok_root_2_0_7_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
            · exact ok_root_2_0_7_b20_b18
            · exact ok_root_2_0_7_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_2_0_7_b20_b20
            · exact ok_root_2_0_7_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1227)
            · exact ok_root_2_0_7_b20_b22
            · exact ok_root_2_0_7_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1260)
            · exact ok_root_2_0_7_b20_b24
            · exact ok_root_2_0_7_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
            · exact ok_root_2_0_7_b20_b26
            · exact ok_root_2_0_7_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
            · exact ok_root_2_0_7_b20_b28
            · exact ok_root_2_0_7_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
            · exact ok_root_2_0_7_b20_b30
            · exact ok_root_2_0_7_b20_b31

private theorem ok_root_2_0_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.r T4_0.l T5_7.r suffix1344 = some suffix1353 := by decide +kernel

private theorem ok_root_2_0_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.r T4_0.r T5_7.l suffix1353 = some suffix1362 := by decide +kernel

private theorem ok_root_2_0_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.r T4_0.r T5_7.r suffix1362 = some suffix1363 := by decide +kernel

private theorem ok_root_2_0_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.l T4_0.l T5_7.l suffix1363 = some suffix1400 := by decide +kernel

private theorem ok_root_2_0_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.l T4_0.l T5_7.r suffix1400 = some suffix1401 := by decide +kernel

private theorem ok_root_2_0_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.l T4_0.r T5_7.l suffix1401 = some suffix1402 := by decide +kernel

private theorem ok_root_2_0_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.l T4_0.r T5_7.r suffix1402 = some suffix1402 := by decide +kernel

private theorem ok_root_2_0_7_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.l suffix1403 = some suffix1436 := by decide +kernel

private theorem ok_root_2_0_7_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.r suffix1436 = some suffix1467 := by decide +kernel

private theorem ok_root_2_0_7_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.l suffix1467 = some suffix1492 := by decide +kernel

private theorem ok_root_2_0_7_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.r suffix1492 = some suffix1509 := by decide +kernel

private theorem ok_root_2_0_7_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.l suffix1509 = some suffix1542 := by decide +kernel

private theorem ok_root_2_0_7_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.r suffix1542 = some suffix1575 := by decide +kernel

private theorem ok_root_2_0_7_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.l suffix1575 = some suffix1608 := by decide +kernel

private theorem ok_root_2_0_7_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.r suffix1608 = some suffix1641 := by decide +kernel

private theorem ok_root_2_0_7_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.l suffix1641 = some suffix1670 := by decide +kernel

private theorem ok_root_2_0_7_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.r suffix1670 = some suffix1681 := by decide +kernel

private theorem ok_root_2_0_7_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.l suffix1681 = some suffix1682 := by decide +kernel

private theorem ok_root_2_0_7_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.r suffix1682 = some suffix1687 := by decide +kernel

private theorem ok_root_2_0_7_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.l suffix1687 = some suffix1720 := by decide +kernel

private theorem ok_root_2_0_7_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.r suffix1720 = some suffix1751 := by decide +kernel

private theorem ok_root_2_0_7_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.l suffix1751 = some suffix1784 := by decide +kernel

private theorem ok_root_2_0_7_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.r suffix1784 = some suffix1813 := by decide +kernel

private theorem ok_root_2_0_7_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.l suffix1813 = some suffix1846 := by decide +kernel

private theorem ok_root_2_0_7_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.r suffix1846 = some suffix1879 := by decide +kernel

private theorem ok_root_2_0_7_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.l suffix1879 = some suffix1904 := by decide +kernel

private theorem ok_root_2_0_7_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.r suffix1904 = some suffix1927 := by decide +kernel

private theorem ok_root_2_0_7_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.l suffix1927 = some suffix1960 := by decide +kernel

private theorem ok_root_2_0_7_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.r suffix1960 = some suffix1993 := by decide +kernel

private theorem ok_root_2_0_7_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.l suffix1993 = some suffix2026 := by decide +kernel

private theorem ok_root_2_0_7_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.r suffix2026 = some suffix2059 := by decide +kernel

private theorem ok_root_2_0_7_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.l suffix2059 = some suffix2092 := by decide +kernel

private theorem ok_root_2_0_7_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.r suffix2092 = some suffix2123 := by decide +kernel

private theorem ok_root_2_0_7_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.l suffix2123 = some suffix2148 := by decide +kernel

private theorem ok_root_2_0_7_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.r suffix2148 = some suffix2169 := by decide +kernel

private theorem ok_root_2_0_7_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.l suffix2169 = some suffix2202 := by decide +kernel

private theorem ok_root_2_0_7_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.r suffix2202 = some suffix2235 := by decide +kernel

private theorem ok_root_2_0_7_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.l suffix2235 = some suffix2268 := by decide +kernel

private theorem ok_root_2_0_7_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.r suffix2268 = some suffix2301 := by decide +kernel

private theorem ok_root_2_0_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.r T4_0.l T5_7.l suffix1402 = some suffix2301 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_2.r T4_0.l T5_7.l suffix1403 = some suffix2301
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1813)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1641)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1436)
            · exact ok_root_2_0_7_b28_b0
            · exact ok_root_2_0_7_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1492)
            · exact ok_root_2_0_7_b28_b2
            · exact ok_root_2_0_7_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1542)
            · exact ok_root_2_0_7_b28_b4
            · exact ok_root_2_0_7_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1608)
            · exact ok_root_2_0_7_b28_b6
            · exact ok_root_2_0_7_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1687)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
            · exact ok_root_2_0_7_b28_b8
            · exact ok_root_2_0_7_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
            · exact ok_root_2_0_7_b28_b10
            · exact ok_root_2_0_7_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_2_0_7_b28_b12
            · exact ok_root_2_0_7_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1784)
            · exact ok_root_2_0_7_b28_b14
            · exact ok_root_2_0_7_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2059)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1846)
            · exact ok_root_2_0_7_b28_b16
            · exact ok_root_2_0_7_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1904)
            · exact ok_root_2_0_7_b28_b18
            · exact ok_root_2_0_7_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
            · exact ok_root_2_0_7_b28_b20
            · exact ok_root_2_0_7_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2026)
            · exact ok_root_2_0_7_b28_b22
            · exact ok_root_2_0_7_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2169)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2092)
            · exact ok_root_2_0_7_b28_b24
            · exact ok_root_2_0_7_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2148)
            · exact ok_root_2_0_7_b28_b26
            · exact ok_root_2_0_7_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
            · exact ok_root_2_0_7_b28_b28
            · exact ok_root_2_0_7_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
            · exact ok_root_2_0_7_b28_b30
            · exact ok_root_2_0_7_b28_b31

private theorem ok_root_2_0_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.r T4_0.l T5_7.r suffix2301 = some suffix2425 := by decide +kernel

private theorem ok_root_2_0_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.r T4_0.r T5_7.l suffix2425 = some suffix2549 := by decide +kernel

private theorem ok_root_2_0_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.r T4_0.r T5_7.r suffix2549 = some suffix2555 := by decide +kernel

private theorem ok_root_2_0_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_2.v).add T4_0.v).add T5_7.v) T1_2 T2_3 T3_2 T4_0 T5_7 suffix789 = some suffix2555 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_3 T3_2 T4_0 T5_7 suffix790 = some suffix2555
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix801)
            · exact ok_root_2_0_7_b0
            · exact ok_root_2_0_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix803)
            · exact ok_root_2_0_7_b2
            · exact ok_root_2_0_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix888)
            · exact ok_root_2_0_7_b4
            · exact ok_root_2_0_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
            · exact ok_root_2_0_7_b6
            · exact ok_root_2_0_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
            · exact ok_root_2_0_7_b8
            · exact ok_root_2_0_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
            · exact ok_root_2_0_7_b10
            · exact ok_root_2_0_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix972)
            · exact ok_root_2_0_7_b12
            · exact ok_root_2_0_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
            · exact ok_root_2_0_7_b14
            · exact ok_root_2_0_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1363)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1026)
            · exact ok_root_2_0_7_b16
            · exact ok_root_2_0_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1028)
            · exact ok_root_2_0_7_b18
            · exact ok_root_2_0_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1344)
            · exact ok_root_2_0_7_b20
            · exact ok_root_2_0_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1362)
            · exact ok_root_2_0_7_b22
            · exact ok_root_2_0_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1402)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
            · exact ok_root_2_0_7_b24
            · exact ok_root_2_0_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1402)
            · exact ok_root_2_0_7_b26
            · exact ok_root_2_0_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2301)
            · exact ok_root_2_0_7_b28
            · exact ok_root_2_0_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2549)
            · exact ok_root_2_0_7_b30
            · exact ok_root_2_0_7_b31

private theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix2555 = some suffix2558 := by decide +kernel

private theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix2558 = some suffix2558 := by decide +kernel

private theorem ok_root_2_0_10 : run_root_2_0 T5_10 suffix2558 = some suffix2558 := by decide +kernel

private theorem ok_root_2_0_11 : run_root_2_0 T5_11 suffix2558 = some suffix2558 := by decide +kernel

private theorem ok_root_2_0 : run_root_2 T4_0 suffix240 = some suffix2558 := by
  have h12 : allH [] run_root_2_0 suffix2558 = some suffix2558 := rfl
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

private theorem ok_root_2_1 : run_root_2 T4_1 suffix2558 = some suffix2562 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix2562 = some suffix2562 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix2562 = some suffix2562 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix2562 = some suffix2562 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix2562 = some suffix2562 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix2562 = some suffix2562 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix2562 = some suffix2562 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix2562 = some suffix2562 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix2562 = some suffix2564 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix2564 = some suffix2658 := by decide +kernel

private noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_2.v).add T4_11.v).add v.v) T1_2 T2_3 T3_2 T4_11 v

private theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix2658 = some suffix2658 := by decide +kernel

private theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix2658 = some suffix2668 := by decide +kernel

private theorem ok_root_2_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.l T4_11.l T5_6.l suffix2669 = some suffix2696 := by decide +kernel

private theorem ok_root_2_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.l T4_11.l T5_6.r suffix2696 = some suffix2793 := by decide +kernel

private theorem ok_root_2_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.l T4_11.r T5_6.l suffix2793 = some suffix2804 := by decide +kernel

private theorem ok_root_2_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.l T4_11.r T5_6.r suffix2804 = some suffix3026 := by decide +kernel

private theorem ok_root_2_11_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.r T4_11.l T5_6.l suffix3026 = some suffix3027 := by decide +kernel

private theorem ok_root_2_11_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.r T4_11.l T5_6.r suffix3027 = some suffix3042 := by decide +kernel

private theorem ok_root_2_11_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_2.r T4_11.r T5_6.l suffix3042 = some suffix3043 := by decide +kernel

private theorem ok_root_2_11_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_2.r T4_11.r T5_6.r suffix3043 = some suffix3140 := by decide +kernel

private theorem ok_root_2_11_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.l T4_11.l T5_6.l suffix3140 = some suffix3151 := by decide +kernel

private theorem ok_root_2_11_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.l T4_11.l T5_6.r suffix3151 = some suffix3166 := by decide +kernel

private theorem ok_root_2_11_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.l T4_11.r T5_6.l suffix3166 = some suffix3167 := by decide +kernel

private theorem ok_root_2_11_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.l T4_11.r T5_6.r suffix3167 = some suffix3183 := by decide +kernel

private theorem ok_root_2_11_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.r T4_11.l T5_6.l suffix3183 = some suffix3184 := by decide +kernel

private theorem ok_root_2_11_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.r T4_11.l T5_6.r suffix3184 = some suffix3199 := by decide +kernel

private theorem ok_root_2_11_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_2.r T4_11.r T5_6.l suffix3199 = some suffix3200 := by decide +kernel

private theorem ok_root_2_11_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_2.r T4_11.r T5_6.r suffix3200 = some suffix3226 := by decide +kernel

private theorem ok_root_2_11_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.l T4_11.l T5_6.l suffix3226 = some suffix3466 := by decide +kernel

private theorem ok_root_2_11_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.l T3_2.l.l T4_11.l.l T5_6.r.l suffix3467 = some suffix3486 := by decide +kernel

private theorem ok_root_2_11_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.l T3_2.l.l T4_11.l.l T5_6.r.r suffix3486 = some suffix3487 := by decide +kernel

private theorem ok_root_2_11_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.l T3_2.l.l T4_11.l.r T5_6.r.l suffix3487 = some suffix3520 := by decide +kernel

private theorem ok_root_2_11_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.l T3_2.l.l T4_11.l.r T5_6.r.r suffix3520 = some suffix3550 := by decide +kernel

private theorem ok_root_2_11_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.l T3_2.l.r T4_11.l.l T5_6.r.l suffix3550 = some suffix3551 := by decide +kernel

private theorem ok_root_2_11_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.l T3_2.l.r T4_11.l.l T5_6.r.r suffix3551 = some suffix3552 := by decide +kernel

private theorem ok_root_2_11_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.l T3_2.l.r T4_11.l.r T5_6.r.l suffix3552 = some suffix3576 := by decide +kernel

private theorem ok_root_2_11_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.l T3_2.l.r T4_11.l.r T5_6.r.r suffix3576 = some suffix3593 := by decide +kernel

private theorem ok_root_2_11_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.r T3_2.l.l T4_11.l.l T5_6.r.l suffix3593 = some suffix3626 := by decide +kernel

private theorem ok_root_2_11_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.r T3_2.l.l T4_11.l.l T5_6.r.r suffix3626 = some suffix3627 := by decide +kernel

private theorem ok_root_2_11_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.r T3_2.l.l T4_11.l.r T5_6.r.l suffix3627 = some suffix3660 := by decide +kernel

private theorem ok_root_2_11_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.r T3_2.l.l T4_11.l.r T5_6.r.r suffix3660 = some suffix3693 := by decide +kernel

private theorem ok_root_2_11_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.r T3_2.l.r T4_11.l.l T5_6.r.l suffix3693 = some suffix3717 := by decide +kernel

private theorem ok_root_2_11_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.r T3_2.l.r T4_11.l.l T5_6.r.r suffix3717 = some suffix3718 := by decide +kernel

private theorem ok_root_2_11_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.r T3_2.l.r T4_11.l.r T5_6.r.l suffix3718 = some suffix3751 := by decide +kernel

private theorem ok_root_2_11_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.r T3_2.l.r T4_11.l.r T5_6.r.r suffix3751 = some suffix3784 := by decide +kernel

private theorem ok_root_2_11_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.l T3_2.l.l T4_11.l.l T5_6.r.l suffix3784 = some suffix3785 := by decide +kernel

private theorem ok_root_2_11_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.l T3_2.l.l T4_11.l.l T5_6.r.r suffix3785 = some suffix3786 := by decide +kernel

private theorem ok_root_2_11_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.l T3_2.l.l T4_11.l.r T5_6.r.l suffix3786 = some suffix3787 := by decide +kernel

private theorem ok_root_2_11_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.l T3_2.l.l T4_11.l.r T5_6.r.r suffix3787 = some suffix3801 := by decide +kernel

private theorem ok_root_2_11_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.l T3_2.l.r T4_11.l.l T5_6.r.l suffix3801 = some suffix3802 := by decide +kernel

private theorem ok_root_2_11_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.l T3_2.l.r T4_11.l.l T5_6.r.r suffix3802 = some suffix3803 := by decide +kernel

private theorem ok_root_2_11_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.l T3_2.l.r T4_11.l.r T5_6.r.l suffix3803 = some suffix3804 := by decide +kernel

private theorem ok_root_2_11_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.l T3_2.l.r T4_11.l.r T5_6.r.r suffix3804 = some suffix3805 := by decide +kernel

private theorem ok_root_2_11_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.r T3_2.l.l T4_11.l.l T5_6.r.l suffix3805 = some suffix3835 := by decide +kernel

private theorem ok_root_2_11_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.r T3_2.l.l T4_11.l.l T5_6.r.r suffix3835 = some suffix3849 := by decide +kernel

private theorem ok_root_2_11_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.r T3_2.l.l T4_11.l.r T5_6.r.l suffix3849 = some suffix3882 := by decide +kernel

private theorem ok_root_2_11_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.r T3_2.l.l T4_11.l.r T5_6.r.r suffix3882 = some suffix3914 := by decide +kernel

private theorem ok_root_2_11_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.r T3_2.l.r T4_11.l.l T5_6.r.l suffix3914 = some suffix3931 := by decide +kernel

private theorem ok_root_2_11_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.r T3_2.l.r T4_11.l.l T5_6.r.r suffix3931 = some suffix3944 := by decide +kernel

private theorem ok_root_2_11_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.r T3_2.l.r T4_11.l.r T5_6.r.l suffix3944 = some suffix3977 := by decide +kernel

private theorem ok_root_2_11_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.r T3_2.l.r T4_11.l.r T5_6.r.r suffix3977 = some suffix4010 := by decide +kernel

private theorem ok_root_2_11_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.l T4_11.l T5_6.r suffix3466 = some suffix4010 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.l T3_2.l T4_11.l T5_6.r suffix3467 = some suffix4010
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3784)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3593)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3550)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
            · exact ok_root_2_11_6_b17_b0
            · exact ok_root_2_11_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3520)
            · exact ok_root_2_11_6_b17_b2
            · exact ok_root_2_11_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3551)
            · exact ok_root_2_11_6_b17_b4
            · exact ok_root_2_11_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
            · exact ok_root_2_11_6_b17_b6
            · exact ok_root_2_11_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3693)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
            · exact ok_root_2_11_6_b17_b8
            · exact ok_root_2_11_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3660)
            · exact ok_root_2_11_6_b17_b10
            · exact ok_root_2_11_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3717)
            · exact ok_root_2_11_6_b17_b12
            · exact ok_root_2_11_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3751)
            · exact ok_root_2_11_6_b17_b14
            · exact ok_root_2_11_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3805)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3801)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3785)
            · exact ok_root_2_11_6_b17_b16
            · exact ok_root_2_11_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3787)
            · exact ok_root_2_11_6_b17_b18
            · exact ok_root_2_11_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3802)
            · exact ok_root_2_11_6_b17_b20
            · exact ok_root_2_11_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3804)
            · exact ok_root_2_11_6_b17_b22
            · exact ok_root_2_11_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
            · exact ok_root_2_11_6_b17_b24
            · exact ok_root_2_11_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3882)
            · exact ok_root_2_11_6_b17_b26
            · exact ok_root_2_11_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3931)
            · exact ok_root_2_11_6_b17_b28
            · exact ok_root_2_11_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3977)
            · exact ok_root_2_11_6_b17_b30
            · exact ok_root_2_11_6_b17_b31

private theorem ok_root_2_11_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.l T4_11.r T5_6.l suffix4010 = some suffix4025 := by decide +kernel

private theorem ok_root_2_11_6_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.l T3_2.l.l T4_11.r.l T5_6.r.l suffix4026 = some suffix4050 := by decide +kernel

private theorem ok_root_2_11_6_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.l T3_2.l.l T4_11.r.l T5_6.r.r suffix4050 = some suffix4081 := by decide +kernel

private theorem ok_root_2_11_6_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.l T3_2.l.l T4_11.r.r T5_6.r.l suffix4081 = some suffix4082 := by decide +kernel

private theorem ok_root_2_11_6_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.l T3_2.l.l T4_11.r.r T5_6.r.r suffix4082 = some suffix4083 := by decide +kernel

private theorem ok_root_2_11_6_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.l T3_2.l.r T4_11.r.l T5_6.r.l suffix4083 = some suffix4114 := by decide +kernel

private theorem ok_root_2_11_6_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.l T3_2.l.r T4_11.r.l T5_6.r.r suffix4114 = some suffix4147 := by decide +kernel

private theorem ok_root_2_11_6_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.l T3_2.l.r T4_11.r.r T5_6.r.l suffix4147 = some suffix4148 := by decide +kernel

private theorem ok_root_2_11_6_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.l T3_2.l.r T4_11.r.r T5_6.r.r suffix4148 = some suffix4175 := by decide +kernel

private theorem ok_root_2_11_6_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.r T3_2.l.l T4_11.r.l T5_6.r.l suffix4175 = some suffix4207 := by decide +kernel

private theorem ok_root_2_11_6_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.r T3_2.l.l T4_11.r.l T5_6.r.r suffix4207 = some suffix4240 := by decide +kernel

private theorem ok_root_2_11_6_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.r T3_2.l.l T4_11.r.r T5_6.r.l suffix4240 = some suffix4241 := by decide +kernel

private theorem ok_root_2_11_6_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.r T3_2.l.l T4_11.r.r T5_6.r.r suffix4241 = some suffix4242 := by decide +kernel

private theorem ok_root_2_11_6_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.r T3_2.l.r T4_11.r.l T5_6.r.l suffix4242 = some suffix4275 := by decide +kernel

private theorem ok_root_2_11_6_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.r T3_2.l.r T4_11.r.l T5_6.r.r suffix4275 = some suffix4308 := by decide +kernel

private theorem ok_root_2_11_6_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.r T3_2.l.r T4_11.r.r T5_6.r.l suffix4308 = some suffix4336 := by decide +kernel

private theorem ok_root_2_11_6_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.r T3_2.l.r T4_11.r.r T5_6.r.r suffix4336 = some suffix4369 := by decide +kernel

private theorem ok_root_2_11_6_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.l T3_2.l.l T4_11.r.l T5_6.r.l suffix4369 = some suffix4370 := by decide +kernel

private theorem ok_root_2_11_6_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.l T3_2.l.l T4_11.r.l T5_6.r.r suffix4370 = some suffix4371 := by decide +kernel

private theorem ok_root_2_11_6_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.l T3_2.l.l T4_11.r.r T5_6.r.l suffix4371 = some suffix4372 := by decide +kernel

private theorem ok_root_2_11_6_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.l T3_2.l.l T4_11.r.r T5_6.r.r suffix4372 = some suffix4373 := by decide +kernel

private theorem ok_root_2_11_6_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.l T3_2.l.r T4_11.r.l T5_6.r.l suffix4373 = some suffix4374 := by decide +kernel

private theorem ok_root_2_11_6_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.l T3_2.l.r T4_11.r.l T5_6.r.r suffix4374 = some suffix4375 := by decide +kernel

private theorem ok_root_2_11_6_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.l T3_2.l.r T4_11.r.r T5_6.r.l suffix4375 = some suffix4376 := by decide +kernel

private theorem ok_root_2_11_6_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.l T3_2.l.r T4_11.r.r T5_6.r.r suffix4376 = some suffix4377 := by decide +kernel

private theorem ok_root_2_11_6_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.r T3_2.l.l T4_11.r.l T5_6.r.l suffix4377 = some suffix4404 := by decide +kernel

private theorem ok_root_2_11_6_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.r T3_2.l.l T4_11.r.l T5_6.r.r suffix4404 = some suffix4437 := by decide +kernel

private theorem ok_root_2_11_6_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.r T3_2.l.l T4_11.r.r T5_6.r.l suffix4437 = some suffix4438 := by decide +kernel

private theorem ok_root_2_11_6_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.r T3_2.l.l T4_11.r.r T5_6.r.r suffix4438 = some suffix4439 := by decide +kernel

private theorem ok_root_2_11_6_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.r T3_2.l.r T4_11.r.l T5_6.r.l suffix4439 = some suffix4472 := by decide +kernel

private theorem ok_root_2_11_6_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.r T3_2.l.r T4_11.r.l T5_6.r.r suffix4472 = some suffix4505 := by decide +kernel

private theorem ok_root_2_11_6_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.r T3_2.l.r T4_11.r.r T5_6.r.l suffix4505 = some suffix4506 := by decide +kernel

private theorem ok_root_2_11_6_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.r T3_2.l.r T4_11.r.r T5_6.r.r suffix4506 = some suffix4539 := by decide +kernel

private theorem ok_root_2_11_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.l T4_11.r T5_6.r suffix4025 = some suffix4539 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.l T3_2.l T4_11.r T5_6.r suffix4026 = some suffix4539
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4369)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4083)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4050)
            · exact ok_root_2_11_6_b19_b0
            · exact ok_root_2_11_6_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4082)
            · exact ok_root_2_11_6_b19_b2
            · exact ok_root_2_11_6_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4114)
            · exact ok_root_2_11_6_b19_b4
            · exact ok_root_2_11_6_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4148)
            · exact ok_root_2_11_6_b19_b6
            · exact ok_root_2_11_6_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4207)
            · exact ok_root_2_11_6_b19_b8
            · exact ok_root_2_11_6_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4241)
            · exact ok_root_2_11_6_b19_b10
            · exact ok_root_2_11_6_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4275)
            · exact ok_root_2_11_6_b19_b12
            · exact ok_root_2_11_6_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4336)
            · exact ok_root_2_11_6_b19_b14
            · exact ok_root_2_11_6_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4370)
            · exact ok_root_2_11_6_b19_b16
            · exact ok_root_2_11_6_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4372)
            · exact ok_root_2_11_6_b19_b18
            · exact ok_root_2_11_6_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4374)
            · exact ok_root_2_11_6_b19_b20
            · exact ok_root_2_11_6_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4376)
            · exact ok_root_2_11_6_b19_b22
            · exact ok_root_2_11_6_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4439)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4404)
            · exact ok_root_2_11_6_b19_b24
            · exact ok_root_2_11_6_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4438)
            · exact ok_root_2_11_6_b19_b26
            · exact ok_root_2_11_6_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4472)
            · exact ok_root_2_11_6_b19_b28
            · exact ok_root_2_11_6_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
            · exact ok_root_2_11_6_b19_b30
            · exact ok_root_2_11_6_b19_b31

private theorem ok_root_2_11_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.r T4_11.l T5_6.l suffix4539 = some suffix4554 := by decide +kernel

private theorem ok_root_2_11_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.r T4_11.l T5_6.r suffix4554 = some suffix4663 := by decide +kernel

private theorem ok_root_2_11_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_2.r T4_11.r T5_6.l suffix4663 = some suffix4678 := by decide +kernel

private theorem ok_root_2_11_6_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.l T5_6.r.l suffix4679 = some suffix4680 := by decide +kernel

private theorem ok_root_2_11_6_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.l T5_6.r.r suffix4680 = some suffix4681 := by decide +kernel

private theorem ok_root_2_11_6_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.r T5_6.r.l suffix4681 = some suffix4682 := by decide +kernel

private theorem ok_root_2_11_6_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.r T5_6.r.r suffix4682 = some suffix4683 := by decide +kernel

private theorem ok_root_2_11_6_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.l T5_6.r.l suffix4683 = some suffix4684 := by decide +kernel

private theorem ok_root_2_11_6_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.l T5_6.r.r suffix4684 = some suffix4685 := by decide +kernel

private theorem ok_root_2_11_6_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.r T5_6.r.l suffix4685 = some suffix4686 := by decide +kernel

private theorem ok_root_2_11_6_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.r T5_6.r.r suffix4686 = some suffix4687 := by decide +kernel

private theorem ok_root_2_11_6_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.l T5_6.r.l suffix4687 = some suffix4720 := by decide +kernel

private theorem ok_root_2_11_6_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.l T5_6.r.r suffix4720 = some suffix4753 := by decide +kernel

private theorem ok_root_2_11_6_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.r T5_6.r.l suffix4753 = some suffix4785 := by decide +kernel

private theorem ok_root_2_11_6_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.r T5_6.r.r suffix4785 = some suffix4818 := by decide +kernel

private theorem ok_root_2_11_6_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.l T5_6.r.l suffix4818 = some suffix4819 := by decide +kernel

private theorem ok_root_2_11_6_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.l T5_6.r.r suffix4819 = some suffix4820 := by decide +kernel

private theorem ok_root_2_11_6_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.r T5_6.r.l suffix4820 = some suffix4821 := by decide +kernel

private theorem ok_root_2_11_6_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.r T5_6.r.r suffix4821 = some suffix4854 := by decide +kernel

private theorem ok_root_2_11_6_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.l T5_6.r.l suffix4854 = some suffix4855 := by decide +kernel

private theorem ok_root_2_11_6_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.l T5_6.r.r suffix4855 = some suffix4856 := by decide +kernel

private theorem ok_root_2_11_6_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.r T5_6.r.l suffix4856 = some suffix4857 := by decide +kernel

private theorem ok_root_2_11_6_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.r T5_6.r.r suffix4857 = some suffix4858 := by decide +kernel

private theorem ok_root_2_11_6_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.l T5_6.r.l suffix4858 = some suffix4859 := by decide +kernel

private theorem ok_root_2_11_6_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.l T5_6.r.r suffix4859 = some suffix4860 := by decide +kernel

private theorem ok_root_2_11_6_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.r T5_6.r.l suffix4860 = some suffix4861 := by decide +kernel

private theorem ok_root_2_11_6_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.r T5_6.r.r suffix4861 = some suffix4862 := by decide +kernel

private theorem ok_root_2_11_6_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.l T5_6.r.l suffix4862 = some suffix4895 := by decide +kernel

private theorem ok_root_2_11_6_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.l T5_6.r.r suffix4895 = some suffix4928 := by decide +kernel

private theorem ok_root_2_11_6_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.r T5_6.r.l suffix4928 = some suffix4959 := by decide +kernel

private theorem ok_root_2_11_6_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.r T5_6.r.r suffix4959 = some suffix4992 := by decide +kernel

private theorem ok_root_2_11_6_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.l T5_6.r.l suffix4992 = some suffix4993 := by decide +kernel

private theorem ok_root_2_11_6_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.l T5_6.r.r suffix4993 = some suffix4994 := by decide +kernel

private theorem ok_root_2_11_6_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.r T5_6.r.l suffix4994 = some suffix4995 := by decide +kernel

private theorem ok_root_2_11_6_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.r T5_6.r.r suffix4995 = some suffix5028 := by decide +kernel

private theorem ok_root_2_11_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_2.r T4_11.r T5_6.r suffix4678 = some suffix5028 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.l T3_2.r T4_11.r T5_6.r suffix4679 = some suffix5028
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4854)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4687)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4683)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4680)
            · exact ok_root_2_11_6_b23_b0
            · exact ok_root_2_11_6_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4682)
            · exact ok_root_2_11_6_b23_b2
            · exact ok_root_2_11_6_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4684)
            · exact ok_root_2_11_6_b23_b4
            · exact ok_root_2_11_6_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4686)
            · exact ok_root_2_11_6_b23_b6
            · exact ok_root_2_11_6_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4818)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4720)
            · exact ok_root_2_11_6_b23_b8
            · exact ok_root_2_11_6_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4785)
            · exact ok_root_2_11_6_b23_b10
            · exact ok_root_2_11_6_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4819)
            · exact ok_root_2_11_6_b23_b12
            · exact ok_root_2_11_6_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4821)
            · exact ok_root_2_11_6_b23_b14
            · exact ok_root_2_11_6_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4862)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4858)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4855)
            · exact ok_root_2_11_6_b23_b16
            · exact ok_root_2_11_6_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4857)
            · exact ok_root_2_11_6_b23_b18
            · exact ok_root_2_11_6_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4859)
            · exact ok_root_2_11_6_b23_b20
            · exact ok_root_2_11_6_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4861)
            · exact ok_root_2_11_6_b23_b22
            · exact ok_root_2_11_6_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4992)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
            · exact ok_root_2_11_6_b23_b24
            · exact ok_root_2_11_6_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4959)
            · exact ok_root_2_11_6_b23_b26
            · exact ok_root_2_11_6_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4993)
            · exact ok_root_2_11_6_b23_b28
            · exact ok_root_2_11_6_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4995)
            · exact ok_root_2_11_6_b23_b30
            · exact ok_root_2_11_6_b23_b31

private theorem ok_root_2_11_6_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.l.l.v) T1_2.r.l T2_3.r.l T3_2.l.l T4_11.l.l T5_6.l.l suffix5029 = some suffix5030 := by decide +kernel

private theorem ok_root_2_11_6_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.l.r.v) T1_2.r.l T2_3.r.l T3_2.l.l T4_11.l.l T5_6.l.r suffix5030 = some suffix5050 := by decide +kernel

private theorem ok_root_2_11_6_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.l.l.v) T1_2.r.l T2_3.r.l T3_2.l.l T4_11.l.r T5_6.l.l suffix5050 = some suffix5051 := by decide +kernel

private theorem ok_root_2_11_6_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.l.r.v) T1_2.r.l T2_3.r.l T3_2.l.l T4_11.l.r T5_6.l.r suffix5051 = some suffix5072 := by decide +kernel

private theorem ok_root_2_11_6_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.l.l.v) T1_2.r.l T2_3.r.l T3_2.l.r T4_11.l.l T5_6.l.l suffix5072 = some suffix5073 := by decide +kernel

private theorem ok_root_2_11_6_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.l.r.v) T1_2.r.l T2_3.r.l T3_2.l.r T4_11.l.l T5_6.l.r suffix5073 = some suffix5102 := by decide +kernel

private theorem ok_root_2_11_6_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.l.l.v) T1_2.r.l T2_3.r.l T3_2.l.r T4_11.l.r T5_6.l.l suffix5102 = some suffix5103 := by decide +kernel

private theorem ok_root_2_11_6_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.l.r.v) T1_2.r.l T2_3.r.l T3_2.l.r T4_11.l.r T5_6.l.r suffix5103 = some suffix5136 := by decide +kernel

private theorem ok_root_2_11_6_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.l.l.v) T1_2.r.l T2_3.r.r T3_2.l.l T4_11.l.l T5_6.l.l suffix5136 = some suffix5137 := by decide +kernel

private theorem ok_root_2_11_6_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.l.r.v) T1_2.r.l T2_3.r.r T3_2.l.l T4_11.l.l T5_6.l.r suffix5137 = some suffix5138 := by decide +kernel

private theorem ok_root_2_11_6_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.l.l.v) T1_2.r.l T2_3.r.r T3_2.l.l T4_11.l.r T5_6.l.l suffix5138 = some suffix5138 := by decide +kernel

private theorem ok_root_2_11_6_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.l.r.v) T1_2.r.l T2_3.r.r T3_2.l.l T4_11.l.r T5_6.l.r suffix5138 = some suffix5139 := by decide +kernel

private theorem ok_root_2_11_6_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.l.l.v) T1_2.r.l T2_3.r.r T3_2.l.r T4_11.l.l T5_6.l.l suffix5139 = some suffix5140 := by decide +kernel

private theorem ok_root_2_11_6_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.l.r.v) T1_2.r.l T2_3.r.r T3_2.l.r T4_11.l.l T5_6.l.r suffix5140 = some suffix5141 := by decide +kernel

private theorem ok_root_2_11_6_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.l.l.v) T1_2.r.l T2_3.r.r T3_2.l.r T4_11.l.r T5_6.l.l suffix5141 = some suffix5142 := by decide +kernel

private theorem ok_root_2_11_6_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.l.r.v) T1_2.r.l T2_3.r.r T3_2.l.r T4_11.l.r T5_6.l.r suffix5142 = some suffix5143 := by decide +kernel

private theorem ok_root_2_11_6_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.l.l.v) T1_2.r.r T2_3.r.l T3_2.l.l T4_11.l.l T5_6.l.l suffix5143 = some suffix5144 := by decide +kernel

private theorem ok_root_2_11_6_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.l.r.v) T1_2.r.r T2_3.r.l T3_2.l.l T4_11.l.l T5_6.l.r suffix5144 = some suffix5170 := by decide +kernel

private theorem ok_root_2_11_6_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.l.l.v) T1_2.r.r T2_3.r.l T3_2.l.l T4_11.l.r T5_6.l.l suffix5170 = some suffix5171 := by decide +kernel

private theorem ok_root_2_11_6_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.l.r.v) T1_2.r.r T2_3.r.l T3_2.l.l T4_11.l.r T5_6.l.r suffix5171 = some suffix5193 := by decide +kernel

private theorem ok_root_2_11_6_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.l.l.v) T1_2.r.r T2_3.r.l T3_2.l.r T4_11.l.l T5_6.l.l suffix5193 = some suffix5194 := by decide +kernel

private theorem ok_root_2_11_6_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.l.r.v) T1_2.r.r T2_3.r.l T3_2.l.r T4_11.l.l T5_6.l.r suffix5194 = some suffix5227 := by decide +kernel

private theorem ok_root_2_11_6_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.l.l.v) T1_2.r.r T2_3.r.l T3_2.l.r T4_11.l.r T5_6.l.l suffix5227 = some suffix5228 := by decide +kernel

private theorem ok_root_2_11_6_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.l.r.v) T1_2.r.r T2_3.r.l T3_2.l.r T4_11.l.r T5_6.l.r suffix5228 = some suffix5261 := by decide +kernel

private theorem ok_root_2_11_6_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.l.l.v) T1_2.r.r T2_3.r.r T3_2.l.l T4_11.l.l T5_6.l.l suffix5261 = some suffix5262 := by decide +kernel

private theorem ok_root_2_11_6_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.l.r.v) T1_2.r.r T2_3.r.r T3_2.l.l T4_11.l.l T5_6.l.r suffix5262 = some suffix5263 := by decide +kernel

private theorem ok_root_2_11_6_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.l.l.v) T1_2.r.r T2_3.r.r T3_2.l.l T4_11.l.r T5_6.l.l suffix5263 = some suffix5264 := by decide +kernel

private theorem ok_root_2_11_6_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.l.r.v) T1_2.r.r T2_3.r.r T3_2.l.l T4_11.l.r T5_6.l.r suffix5264 = some suffix5265 := by decide +kernel

private theorem ok_root_2_11_6_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.l.l.v) T1_2.r.r T2_3.r.r T3_2.l.r T4_11.l.l T5_6.l.l suffix5265 = some suffix5266 := by decide +kernel

private theorem ok_root_2_11_6_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.l.r.v) T1_2.r.r T2_3.r.r T3_2.l.r T4_11.l.l T5_6.l.r suffix5266 = some suffix5283 := by decide +kernel

private theorem ok_root_2_11_6_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.l.l.v) T1_2.r.r T2_3.r.r T3_2.l.r T4_11.l.r T5_6.l.l suffix5283 = some suffix5284 := by decide +kernel

private theorem ok_root_2_11_6_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.l.r.v) T1_2.r.r T2_3.r.r T3_2.l.r T4_11.l.r T5_6.l.r suffix5284 = some suffix5316 := by decide +kernel

private theorem ok_root_2_11_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.l T4_11.l T5_6.l suffix5028 = some suffix5316 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_2.l T4_11.l T5_6.l suffix5029 = some suffix5316
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5143)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5136)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5072)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5030)
            · exact ok_root_2_11_6_b24_b0
            · exact ok_root_2_11_6_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5051)
            · exact ok_root_2_11_6_b24_b2
            · exact ok_root_2_11_6_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5073)
            · exact ok_root_2_11_6_b24_b4
            · exact ok_root_2_11_6_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5103)
            · exact ok_root_2_11_6_b24_b6
            · exact ok_root_2_11_6_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5137)
            · exact ok_root_2_11_6_b24_b8
            · exact ok_root_2_11_6_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5138)
            · exact ok_root_2_11_6_b24_b10
            · exact ok_root_2_11_6_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5140)
            · exact ok_root_2_11_6_b24_b12
            · exact ok_root_2_11_6_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5142)
            · exact ok_root_2_11_6_b24_b14
            · exact ok_root_2_11_6_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5261)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5144)
            · exact ok_root_2_11_6_b24_b16
            · exact ok_root_2_11_6_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
            · exact ok_root_2_11_6_b24_b18
            · exact ok_root_2_11_6_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5194)
            · exact ok_root_2_11_6_b24_b20
            · exact ok_root_2_11_6_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
            · exact ok_root_2_11_6_b24_b22
            · exact ok_root_2_11_6_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5262)
            · exact ok_root_2_11_6_b24_b24
            · exact ok_root_2_11_6_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5264)
            · exact ok_root_2_11_6_b24_b26
            · exact ok_root_2_11_6_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5266)
            · exact ok_root_2_11_6_b24_b28
            · exact ok_root_2_11_6_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5284)
            · exact ok_root_2_11_6_b24_b30
            · exact ok_root_2_11_6_b24_b31

private theorem ok_root_2_11_6_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.l suffix5317 = some suffix5341 := by decide +kernel

private theorem ok_root_2_11_6_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.r suffix5341 = some suffix5342 := by decide +kernel

private theorem ok_root_2_11_6_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.l suffix5342 = some suffix5374 := by decide +kernel

private theorem ok_root_2_11_6_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.r suffix5374 = some suffix5401 := by decide +kernel

private theorem ok_root_2_11_6_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.l suffix5401 = some suffix5432 := by decide +kernel

private theorem ok_root_2_11_6_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.r suffix5432 = some suffix5433 := by decide +kernel

private theorem ok_root_2_11_6_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.l suffix5433 = some suffix5466 := by decide +kernel

private theorem ok_root_2_11_6_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.r suffix5466 = some suffix5499 := by decide +kernel

private theorem ok_root_2_11_6_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.l suffix5499 = some suffix5500 := by decide +kernel

private theorem ok_root_2_11_6_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.r suffix5500 = some suffix5501 := by decide +kernel

private theorem ok_root_2_11_6_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.l suffix5501 = some suffix5502 := by decide +kernel

private theorem ok_root_2_11_6_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.r suffix5502 = some suffix5503 := by decide +kernel

private theorem ok_root_2_11_6_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.l suffix5503 = some suffix5504 := by decide +kernel

private theorem ok_root_2_11_6_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.r suffix5504 = some suffix5505 := by decide +kernel

private theorem ok_root_2_11_6_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.l suffix5505 = some suffix5506 := by decide +kernel

private theorem ok_root_2_11_6_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.r suffix5506 = some suffix5532 := by decide +kernel

private theorem ok_root_2_11_6_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.l suffix5532 = some suffix5563 := by decide +kernel

private theorem ok_root_2_11_6_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.r suffix5563 = some suffix5578 := by decide +kernel

private theorem ok_root_2_11_6_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.l suffix5578 = some suffix5611 := by decide +kernel

private theorem ok_root_2_11_6_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.r suffix5611 = some suffix5644 := by decide +kernel

private theorem ok_root_2_11_6_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.l suffix5644 = some suffix5677 := by decide +kernel

private theorem ok_root_2_11_6_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.r suffix5677 = some suffix5678 := by decide +kernel

private theorem ok_root_2_11_6_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.l suffix5678 = some suffix5711 := by decide +kernel

private theorem ok_root_2_11_6_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.r suffix5711 = some suffix5744 := by decide +kernel

private theorem ok_root_2_11_6_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.l suffix5744 = some suffix5754 := by decide +kernel

private theorem ok_root_2_11_6_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.r suffix5754 = some suffix5755 := by decide +kernel

private theorem ok_root_2_11_6_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.l suffix5755 = some suffix5778 := by decide +kernel

private theorem ok_root_2_11_6_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.r suffix5778 = some suffix5779 := by decide +kernel

private theorem ok_root_2_11_6_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.l suffix5779 = some suffix5806 := by decide +kernel

private theorem ok_root_2_11_6_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.r suffix5806 = some suffix5807 := by decide +kernel

private theorem ok_root_2_11_6_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.l suffix5807 = some suffix5840 := by decide +kernel

private theorem ok_root_2_11_6_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.r suffix5840 = some suffix5873 := by decide +kernel

private theorem ok_root_2_11_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.l T4_11.l T5_6.r suffix5316 = some suffix5873 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_2.l T4_11.l T5_6.r suffix5317 = some suffix5873
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5532)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5499)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5341)
            · exact ok_root_2_11_6_b25_b0
            · exact ok_root_2_11_6_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5374)
            · exact ok_root_2_11_6_b25_b2
            · exact ok_root_2_11_6_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5432)
            · exact ok_root_2_11_6_b25_b4
            · exact ok_root_2_11_6_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5466)
            · exact ok_root_2_11_6_b25_b6
            · exact ok_root_2_11_6_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5500)
            · exact ok_root_2_11_6_b25_b8
            · exact ok_root_2_11_6_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5502)
            · exact ok_root_2_11_6_b25_b10
            · exact ok_root_2_11_6_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5504)
            · exact ok_root_2_11_6_b25_b12
            · exact ok_root_2_11_6_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5506)
            · exact ok_root_2_11_6_b25_b14
            · exact ok_root_2_11_6_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5744)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5644)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5563)
            · exact ok_root_2_11_6_b25_b16
            · exact ok_root_2_11_6_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5611)
            · exact ok_root_2_11_6_b25_b18
            · exact ok_root_2_11_6_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5677)
            · exact ok_root_2_11_6_b25_b20
            · exact ok_root_2_11_6_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5711)
            · exact ok_root_2_11_6_b25_b22
            · exact ok_root_2_11_6_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5754)
            · exact ok_root_2_11_6_b25_b24
            · exact ok_root_2_11_6_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5778)
            · exact ok_root_2_11_6_b25_b26
            · exact ok_root_2_11_6_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5806)
            · exact ok_root_2_11_6_b25_b28
            · exact ok_root_2_11_6_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5840)
            · exact ok_root_2_11_6_b25_b30
            · exact ok_root_2_11_6_b25_b31

private theorem ok_root_2_11_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.l T4_11.r T5_6.l suffix5873 = some suffix5889 := by decide +kernel

private theorem ok_root_2_11_6_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.l suffix5890 = some suffix5912 := by decide +kernel

private theorem ok_root_2_11_6_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.r suffix5912 = some suffix5938 := by decide +kernel

private theorem ok_root_2_11_6_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.l suffix5938 = some suffix5939 := by decide +kernel

private theorem ok_root_2_11_6_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.r suffix5939 = some suffix5940 := by decide +kernel

private theorem ok_root_2_11_6_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.l.r T4_11.r.l T5_6.r.l suffix5940 = some suffix5973 := by decide +kernel

private theorem ok_root_2_11_6_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.l.r T4_11.r.l T5_6.r.r suffix5973 = some suffix6006 := by decide +kernel

private theorem ok_root_2_11_6_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.l.r T4_11.r.r T5_6.r.l suffix6006 = some suffix6036 := by decide +kernel

private theorem ok_root_2_11_6_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.l.r T4_11.r.r T5_6.r.r suffix6036 = some suffix6069 := by decide +kernel

private theorem ok_root_2_11_6_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.l.l T4_11.r.l T5_6.r.l suffix6069 = some suffix6070 := by decide +kernel

private theorem ok_root_2_11_6_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.l.l T4_11.r.l T5_6.r.r suffix6070 = some suffix6071 := by decide +kernel

private theorem ok_root_2_11_6_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.l.l T4_11.r.r T5_6.r.l suffix6071 = some suffix6071 := by decide +kernel

private theorem ok_root_2_11_6_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.l.l T4_11.r.r T5_6.r.r suffix6071 = some suffix6072 := by decide +kernel

private theorem ok_root_2_11_6_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.l.r T4_11.r.l T5_6.r.l suffix6072 = some suffix6073 := by decide +kernel

private theorem ok_root_2_11_6_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.l.r T4_11.r.l T5_6.r.r suffix6073 = some suffix6103 := by decide +kernel

private theorem ok_root_2_11_6_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.l.r T4_11.r.r T5_6.r.l suffix6103 = some suffix6104 := by decide +kernel

private theorem ok_root_2_11_6_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.l.r T4_11.r.r T5_6.r.r suffix6104 = some suffix6105 := by decide +kernel

private theorem ok_root_2_11_6_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.l suffix6105 = some suffix6131 := by decide +kernel

private theorem ok_root_2_11_6_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.r suffix6131 = some suffix6161 := by decide +kernel

private theorem ok_root_2_11_6_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.l suffix6161 = some suffix6162 := by decide +kernel

private theorem ok_root_2_11_6_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.r suffix6162 = some suffix6163 := by decide +kernel

private theorem ok_root_2_11_6_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.l.r T4_11.r.l T5_6.r.l suffix6163 = some suffix6196 := by decide +kernel

private theorem ok_root_2_11_6_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.l.r T4_11.r.l T5_6.r.r suffix6196 = some suffix6229 := by decide +kernel

private theorem ok_root_2_11_6_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.l.r T4_11.r.r T5_6.r.l suffix6229 = some suffix6259 := by decide +kernel

private theorem ok_root_2_11_6_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.l.r T4_11.r.r T5_6.r.r suffix6259 = some suffix6292 := by decide +kernel

private theorem ok_root_2_11_6_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.l.l T4_11.r.l T5_6.r.l suffix6292 = some suffix6293 := by decide +kernel

private theorem ok_root_2_11_6_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.l.l T4_11.r.l T5_6.r.r suffix6293 = some suffix6294 := by decide +kernel

private theorem ok_root_2_11_6_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.l.l T4_11.r.r T5_6.r.l suffix6294 = some suffix6295 := by decide +kernel

private theorem ok_root_2_11_6_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.l.l T4_11.r.r T5_6.r.r suffix6295 = some suffix6296 := by decide +kernel

private theorem ok_root_2_11_6_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.l.r T4_11.r.l T5_6.r.l suffix6296 = some suffix6329 := by decide +kernel

private theorem ok_root_2_11_6_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.l.r T4_11.r.l T5_6.r.r suffix6329 = some suffix6362 := by decide +kernel

private theorem ok_root_2_11_6_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.l.r T4_11.r.r T5_6.r.l suffix6362 = some suffix6363 := by decide +kernel

private theorem ok_root_2_11_6_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.l.r T4_11.r.r T5_6.r.r suffix6363 = some suffix6395 := by decide +kernel

private theorem ok_root_2_11_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.l T4_11.r T5_6.r suffix5889 = some suffix6395 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_2.l T4_11.r T5_6.r suffix5890 = some suffix6395
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6105)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6069)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5940)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5912)
            · exact ok_root_2_11_6_b27_b0
            · exact ok_root_2_11_6_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5939)
            · exact ok_root_2_11_6_b27_b2
            · exact ok_root_2_11_6_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5973)
            · exact ok_root_2_11_6_b27_b4
            · exact ok_root_2_11_6_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6036)
            · exact ok_root_2_11_6_b27_b6
            · exact ok_root_2_11_6_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6070)
            · exact ok_root_2_11_6_b27_b8
            · exact ok_root_2_11_6_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6071)
            · exact ok_root_2_11_6_b27_b10
            · exact ok_root_2_11_6_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6073)
            · exact ok_root_2_11_6_b27_b12
            · exact ok_root_2_11_6_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6104)
            · exact ok_root_2_11_6_b27_b14
            · exact ok_root_2_11_6_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6292)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6163)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6131)
            · exact ok_root_2_11_6_b27_b16
            · exact ok_root_2_11_6_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6162)
            · exact ok_root_2_11_6_b27_b18
            · exact ok_root_2_11_6_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6196)
            · exact ok_root_2_11_6_b27_b20
            · exact ok_root_2_11_6_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6259)
            · exact ok_root_2_11_6_b27_b22
            · exact ok_root_2_11_6_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6296)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6293)
            · exact ok_root_2_11_6_b27_b24
            · exact ok_root_2_11_6_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6295)
            · exact ok_root_2_11_6_b27_b26
            · exact ok_root_2_11_6_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6329)
            · exact ok_root_2_11_6_b27_b28
            · exact ok_root_2_11_6_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6363)
            · exact ok_root_2_11_6_b27_b30
            · exact ok_root_2_11_6_b27_b31

private theorem ok_root_2_11_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.r T4_11.l T5_6.l suffix6395 = some suffix6492 := by decide +kernel

private theorem ok_root_2_11_6_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_11.l.l T5_6.r.l suffix6493 = some suffix6494 := by decide +kernel

private theorem ok_root_2_11_6_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_11.l.l T5_6.r.r suffix6494 = some suffix6495 := by decide +kernel

private theorem ok_root_2_11_6_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_11.l.r T5_6.r.l suffix6495 = some suffix6528 := by decide +kernel

private theorem ok_root_2_11_6_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_11.l.r T5_6.r.r suffix6528 = some suffix6561 := by decide +kernel

private theorem ok_root_2_11_6_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_11.l.l T5_6.r.l suffix6561 = some suffix6562 := by decide +kernel

private theorem ok_root_2_11_6_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_11.l.l T5_6.r.r suffix6562 = some suffix6563 := by decide +kernel

private theorem ok_root_2_11_6_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_11.l.r T5_6.r.l suffix6563 = some suffix6564 := by decide +kernel

private theorem ok_root_2_11_6_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_11.l.r T5_6.r.r suffix6564 = some suffix6565 := by decide +kernel

private theorem ok_root_2_11_6_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_11.l.l T5_6.r.l suffix6565 = some suffix6566 := by decide +kernel

private theorem ok_root_2_11_6_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_11.l.l T5_6.r.r suffix6566 = some suffix6567 := by decide +kernel

private theorem ok_root_2_11_6_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_11.l.r T5_6.r.l suffix6567 = some suffix6599 := by decide +kernel

private theorem ok_root_2_11_6_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_11.l.r T5_6.r.r suffix6599 = some suffix6630 := by decide +kernel

private theorem ok_root_2_11_6_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_11.l.l T5_6.r.l suffix6630 = some suffix6631 := by decide +kernel

private theorem ok_root_2_11_6_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_11.l.l T5_6.r.r suffix6631 = some suffix6632 := by decide +kernel

private theorem ok_root_2_11_6_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_11.l.r T5_6.r.l suffix6632 = some suffix6633 := by decide +kernel

private theorem ok_root_2_11_6_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_11.l.r T5_6.r.r suffix6633 = some suffix6634 := by decide +kernel

private theorem ok_root_2_11_6_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_11.l.l T5_6.r.l suffix6634 = some suffix6635 := by decide +kernel

private theorem ok_root_2_11_6_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_11.l.l T5_6.r.r suffix6635 = some suffix6636 := by decide +kernel

private theorem ok_root_2_11_6_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_11.l.r T5_6.r.l suffix6636 = some suffix6669 := by decide +kernel

private theorem ok_root_2_11_6_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_11.l.r T5_6.r.r suffix6669 = some suffix6702 := by decide +kernel

private theorem ok_root_2_11_6_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_11.l.l T5_6.r.l suffix6702 = some suffix6703 := by decide +kernel

private theorem ok_root_2_11_6_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_11.l.l T5_6.r.r suffix6703 = some suffix6704 := by decide +kernel

private theorem ok_root_2_11_6_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_11.l.r T5_6.r.l suffix6704 = some suffix6734 := by decide +kernel

private theorem ok_root_2_11_6_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_11.l.r T5_6.r.r suffix6734 = some suffix6735 := by decide +kernel

private theorem ok_root_2_11_6_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_11.l.l T5_6.r.l suffix6735 = some suffix6736 := by decide +kernel

private theorem ok_root_2_11_6_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_11.l.l T5_6.r.r suffix6736 = some suffix6737 := by decide +kernel

private theorem ok_root_2_11_6_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_11.l.r T5_6.r.l suffix6737 = some suffix6770 := by decide +kernel

private theorem ok_root_2_11_6_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_11.l.r T5_6.r.r suffix6770 = some suffix6803 := by decide +kernel

private theorem ok_root_2_11_6_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_11.l.l T5_6.r.l suffix6803 = some suffix6804 := by decide +kernel

private theorem ok_root_2_11_6_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_11.l.l T5_6.r.r suffix6804 = some suffix6805 := by decide +kernel

private theorem ok_root_2_11_6_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_11.l.r T5_6.r.l suffix6805 = some suffix6838 := by decide +kernel

private theorem ok_root_2_11_6_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_11.l.r T5_6.r.r suffix6838 = some suffix6871 := by decide +kernel

private theorem ok_root_2_11_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.r T4_11.l T5_6.r suffix6492 = some suffix6871 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_2.r T4_11.l T5_6.r suffix6493 = some suffix6871
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6634)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6565)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6561)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6494)
            · exact ok_root_2_11_6_b29_b0
            · exact ok_root_2_11_6_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6528)
            · exact ok_root_2_11_6_b29_b2
            · exact ok_root_2_11_6_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6563)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6562)
            · exact ok_root_2_11_6_b29_b4
            · exact ok_root_2_11_6_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6564)
            · exact ok_root_2_11_6_b29_b6
            · exact ok_root_2_11_6_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6566)
            · exact ok_root_2_11_6_b29_b8
            · exact ok_root_2_11_6_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6599)
            · exact ok_root_2_11_6_b29_b10
            · exact ok_root_2_11_6_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6631)
            · exact ok_root_2_11_6_b29_b12
            · exact ok_root_2_11_6_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6633)
            · exact ok_root_2_11_6_b29_b14
            · exact ok_root_2_11_6_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6735)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6702)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6635)
            · exact ok_root_2_11_6_b29_b16
            · exact ok_root_2_11_6_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6669)
            · exact ok_root_2_11_6_b29_b18
            · exact ok_root_2_11_6_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6703)
            · exact ok_root_2_11_6_b29_b20
            · exact ok_root_2_11_6_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6734)
            · exact ok_root_2_11_6_b29_b22
            · exact ok_root_2_11_6_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6736)
            · exact ok_root_2_11_6_b29_b24
            · exact ok_root_2_11_6_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6770)
            · exact ok_root_2_11_6_b29_b26
            · exact ok_root_2_11_6_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6804)
            · exact ok_root_2_11_6_b29_b28
            · exact ok_root_2_11_6_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6838)
            · exact ok_root_2_11_6_b29_b30
            · exact ok_root_2_11_6_b29_b31

private theorem ok_root_2_11_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_2.r T4_11.r T5_6.l suffix6871 = some suffix6961 := by decide +kernel

private theorem ok_root_2_11_6_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_11.r.l T5_6.r.l suffix6962 = some suffix6995 := by decide +kernel

private theorem ok_root_2_11_6_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_11.r.l T5_6.r.r suffix6995 = some suffix7028 := by decide +kernel

private theorem ok_root_2_11_6_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_11.r.r T5_6.r.l suffix7028 = some suffix7061 := by decide +kernel

private theorem ok_root_2_11_6_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_11.r.r T5_6.r.r suffix7061 = some suffix7094 := by decide +kernel

private theorem ok_root_2_11_6_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_11.r.l T5_6.r.l suffix7094 = some suffix7095 := by decide +kernel

private theorem ok_root_2_11_6_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_11.r.l T5_6.r.r suffix7095 = some suffix7128 := by decide +kernel

private theorem ok_root_2_11_6_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_11.r.r T5_6.r.l suffix7128 = some suffix7129 := by decide +kernel

private theorem ok_root_2_11_6_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_11.r.r T5_6.r.r suffix7129 = some suffix7162 := by decide +kernel

private theorem ok_root_2_11_6_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_11.r.l T5_6.r.l suffix7162 = some suffix7195 := by decide +kernel

private theorem ok_root_2_11_6_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_11.r.l T5_6.r.r suffix7195 = some suffix7228 := by decide +kernel

private theorem ok_root_2_11_6_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_11.r.r T5_6.r.l suffix7228 = some suffix7229 := by decide +kernel

private theorem ok_root_2_11_6_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_11.r.r T5_6.r.r suffix7229 = some suffix7262 := by decide +kernel

private theorem ok_root_2_11_6_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_11.r.l T5_6.r.l suffix7262 = some suffix7263 := by decide +kernel

private theorem ok_root_2_11_6_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_11.r.l T5_6.r.r suffix7263 = some suffix7296 := by decide +kernel

private theorem ok_root_2_11_6_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_11.r.r T5_6.r.l suffix7296 = some suffix7297 := by decide +kernel

private theorem ok_root_2_11_6_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_11.r.r T5_6.r.r suffix7297 = some suffix7330 := by decide +kernel

private theorem ok_root_2_11_6_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_11.r.l T5_6.r.l suffix7330 = some suffix7363 := by decide +kernel

private theorem ok_root_2_11_6_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_11.r.l T5_6.r.r suffix7363 = some suffix7396 := by decide +kernel

private theorem ok_root_2_11_6_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_11.r.r T5_6.r.l suffix7396 = some suffix7429 := by decide +kernel

private theorem ok_root_2_11_6_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_11.r.r T5_6.r.r suffix7429 = some suffix7462 := by decide +kernel

private theorem ok_root_2_11_6_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_11.r.l T5_6.r.l suffix7462 = some suffix7495 := by decide +kernel

private theorem ok_root_2_11_6_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_11.r.l T5_6.r.r suffix7495 = some suffix7528 := by decide +kernel

private theorem ok_root_2_11_6_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_11.r.r T5_6.r.l suffix7528 = some suffix7561 := by decide +kernel

private theorem ok_root_2_11_6_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_11.r.r T5_6.r.r suffix7561 = some suffix7594 := by decide +kernel

private theorem ok_root_2_11_6_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_11.r.l T5_6.r.l suffix7594 = some suffix7627 := by decide +kernel

private theorem ok_root_2_11_6_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_11.r.l T5_6.r.r suffix7627 = some suffix7660 := by decide +kernel

private theorem ok_root_2_11_6_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_11.r.r T5_6.r.l suffix7660 = some suffix7693 := by decide +kernel

private theorem ok_root_2_11_6_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_11.r.r T5_6.r.r suffix7693 = some suffix7726 := by decide +kernel

private theorem ok_root_2_11_6_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_11.r.l T5_6.r.l suffix7726 = some suffix7759 := by decide +kernel

private theorem ok_root_2_11_6_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_11.r.l T5_6.r.r suffix7759 = some suffix7792 := by decide +kernel

private theorem ok_root_2_11_6_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_11.r.r T5_6.r.l suffix7792 = some suffix7825 := by decide +kernel

private theorem ok_root_2_11_6_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_11.r.r T5_6.r.r suffix7825 = some suffix7858 := by decide +kernel

private theorem ok_root_2_11_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_2.r T4_11.r T5_6.r suffix6961 = some suffix7858 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_2.r T4_11.r T5_6.r suffix6962 = some suffix7858
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7330)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7162)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6995)
            · exact ok_root_2_11_6_b31_b0
            · exact ok_root_2_11_6_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7061)
            · exact ok_root_2_11_6_b31_b2
            · exact ok_root_2_11_6_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7095)
            · exact ok_root_2_11_6_b31_b4
            · exact ok_root_2_11_6_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7129)
            · exact ok_root_2_11_6_b31_b6
            · exact ok_root_2_11_6_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7262)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7195)
            · exact ok_root_2_11_6_b31_b8
            · exact ok_root_2_11_6_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7229)
            · exact ok_root_2_11_6_b31_b10
            · exact ok_root_2_11_6_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7263)
            · exact ok_root_2_11_6_b31_b12
            · exact ok_root_2_11_6_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7297)
            · exact ok_root_2_11_6_b31_b14
            · exact ok_root_2_11_6_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7594)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7363)
            · exact ok_root_2_11_6_b31_b16
            · exact ok_root_2_11_6_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
            · exact ok_root_2_11_6_b31_b18
            · exact ok_root_2_11_6_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7495)
            · exact ok_root_2_11_6_b31_b20
            · exact ok_root_2_11_6_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7561)
            · exact ok_root_2_11_6_b31_b22
            · exact ok_root_2_11_6_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7726)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7627)
            · exact ok_root_2_11_6_b31_b24
            · exact ok_root_2_11_6_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7693)
            · exact ok_root_2_11_6_b31_b26
            · exact ok_root_2_11_6_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7759)
            · exact ok_root_2_11_6_b31_b28
            · exact ok_root_2_11_6_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7825)
            · exact ok_root_2_11_6_b31_b30
            · exact ok_root_2_11_6_b31_b31

private theorem ok_root_2_11_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_2.v).add T4_11.v).add T5_6.v) T1_2 T2_3 T3_2 T4_11 T5_6 suffix2668 = some suffix7858 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_3 T3_2 T4_11 T5_6 suffix2669 = some suffix7858
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3226)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3140)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2696)
            · exact ok_root_2_11_6_b0
            · exact ok_root_2_11_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2804)
            · exact ok_root_2_11_6_b2
            · exact ok_root_2_11_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
            · exact ok_root_2_11_6_b4
            · exact ok_root_2_11_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3043)
            · exact ok_root_2_11_6_b6
            · exact ok_root_2_11_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
            · exact ok_root_2_11_6_b8
            · exact ok_root_2_11_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3167)
            · exact ok_root_2_11_6_b10
            · exact ok_root_2_11_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3184)
            · exact ok_root_2_11_6_b12
            · exact ok_root_2_11_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3200)
            · exact ok_root_2_11_6_b14
            · exact ok_root_2_11_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5028)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3466)
            · exact ok_root_2_11_6_b16
            · exact ok_root_2_11_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4025)
            · exact ok_root_2_11_6_b18
            · exact ok_root_2_11_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4554)
            · exact ok_root_2_11_6_b20
            · exact ok_root_2_11_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4678)
            · exact ok_root_2_11_6_b22
            · exact ok_root_2_11_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6395)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5316)
            · exact ok_root_2_11_6_b24
            · exact ok_root_2_11_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5889)
            · exact ok_root_2_11_6_b26
            · exact ok_root_2_11_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6492)
            · exact ok_root_2_11_6_b28
            · exact ok_root_2_11_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6961)
            · exact ok_root_2_11_6_b30
            · exact ok_root_2_11_6_b31

private theorem ok_root_2_11_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.l T4_11.l T5_7.l suffix7859 = some suffix7866 := by decide +kernel

private theorem ok_root_2_11_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.l T4_11.l T5_7.r suffix7866 = some suffix7866 := by decide +kernel

private theorem ok_root_2_11_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.l T4_11.r T5_7.l suffix7866 = some suffix7957 := by decide +kernel

private theorem ok_root_2_11_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.l T4_11.r T5_7.r suffix7957 = some suffix7958 := by decide +kernel

private theorem ok_root_2_11_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.r T4_11.l T5_7.l suffix7958 = some suffix7961 := by decide +kernel

private theorem ok_root_2_11_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.r T4_11.l T5_7.r suffix7961 = some suffix7961 := by decide +kernel

private theorem ok_root_2_11_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.r T4_11.r T5_7.l suffix7961 = some suffix8043 := by decide +kernel

private theorem ok_root_2_11_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.r T4_11.r T5_7.r suffix8043 = some suffix8045 := by decide +kernel

private theorem ok_root_2_11_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.l T4_11.l T5_7.l suffix8045 = some suffix8049 := by decide +kernel

private theorem ok_root_2_11_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.l T4_11.l T5_7.r suffix8049 = some suffix8049 := by decide +kernel

private theorem ok_root_2_11_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.l T4_11.r T5_7.l suffix8049 = some suffix8066 := by decide +kernel

private theorem ok_root_2_11_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.l T4_11.r T5_7.r suffix8066 = some suffix8066 := by decide +kernel

private theorem ok_root_2_11_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.r T4_11.l T5_7.l suffix8066 = some suffix8067 := by decide +kernel

private theorem ok_root_2_11_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.r T4_11.l T5_7.r suffix8067 = some suffix8067 := by decide +kernel

private theorem ok_root_2_11_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.r T4_11.r T5_7.l suffix8067 = some suffix8142 := by decide +kernel

private theorem ok_root_2_11_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.r T4_11.r T5_7.r suffix8142 = some suffix8145 := by decide +kernel

private theorem ok_root_2_11_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.l T4_11.l T5_7.l suffix8145 = some suffix8218 := by decide +kernel

private theorem ok_root_2_11_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.l T4_11.l T5_7.r suffix8218 = some suffix8219 := by decide +kernel

private theorem ok_root_2_11_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.l T4_11.r T5_7.l suffix8219 = some suffix8420 := by decide +kernel

private theorem ok_root_2_11_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.l T4_11.r T5_7.r suffix8420 = some suffix8423 := by decide +kernel

private theorem ok_root_2_11_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.r T4_11.l T5_7.l suffix8423 = some suffix8432 := by decide +kernel

private theorem ok_root_2_11_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.r T4_11.l T5_7.r suffix8432 = some suffix8432 := by decide +kernel

private theorem ok_root_2_11_7_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.l T5_7.l.l suffix8433 = some suffix8434 := by decide +kernel

private theorem ok_root_2_11_7_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.l T5_7.l.r suffix8434 = some suffix8435 := by decide +kernel

private theorem ok_root_2_11_7_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.r T5_7.l.l suffix8435 = some suffix8436 := by decide +kernel

private theorem ok_root_2_11_7_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.r T5_7.l.r suffix8436 = some suffix8437 := by decide +kernel

private theorem ok_root_2_11_7_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.l T5_7.l.l suffix8437 = some suffix8438 := by decide +kernel

private theorem ok_root_2_11_7_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.l T5_7.l.r suffix8438 = some suffix8438 := by decide +kernel

private theorem ok_root_2_11_7_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.r T5_7.l.l suffix8438 = some suffix8439 := by decide +kernel

private theorem ok_root_2_11_7_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.r T5_7.l.r suffix8439 = some suffix8440 := by decide +kernel

private theorem ok_root_2_11_7_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.l T5_7.l.l suffix8440 = some suffix8473 := by decide +kernel

private theorem ok_root_2_11_7_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.l T5_7.l.r suffix8473 = some suffix8474 := by decide +kernel

private theorem ok_root_2_11_7_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.r T5_7.l.l suffix8474 = some suffix8507 := by decide +kernel

private theorem ok_root_2_11_7_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.r T5_7.l.r suffix8507 = some suffix8534 := by decide +kernel

private theorem ok_root_2_11_7_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.l T5_7.l.l suffix8534 = some suffix8535 := by decide +kernel

private theorem ok_root_2_11_7_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.l T5_7.l.r suffix8535 = some suffix8536 := by decide +kernel

private theorem ok_root_2_11_7_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.r T5_7.l.l suffix8536 = some suffix8569 := by decide +kernel

private theorem ok_root_2_11_7_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.r T5_7.l.r suffix8569 = some suffix8589 := by decide +kernel

private theorem ok_root_2_11_7_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.l T5_7.l.l suffix8589 = some suffix8590 := by decide +kernel

private theorem ok_root_2_11_7_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.l T5_7.l.r suffix8590 = some suffix8591 := by decide +kernel

private theorem ok_root_2_11_7_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.r T5_7.l.l suffix8591 = some suffix8592 := by decide +kernel

private theorem ok_root_2_11_7_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.r T5_7.l.r suffix8592 = some suffix8593 := by decide +kernel

private theorem ok_root_2_11_7_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.l T5_7.l.l suffix8593 = some suffix8594 := by decide +kernel

private theorem ok_root_2_11_7_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.l T5_7.l.r suffix8594 = some suffix8594 := by decide +kernel

private theorem ok_root_2_11_7_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.r T5_7.l.l suffix8594 = some suffix8595 := by decide +kernel

private theorem ok_root_2_11_7_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.r T5_7.l.r suffix8595 = some suffix8595 := by decide +kernel

private theorem ok_root_2_11_7_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.l T5_7.l.l suffix8595 = some suffix8627 := by decide +kernel

private theorem ok_root_2_11_7_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.l T5_7.l.r suffix8627 = some suffix8628 := by decide +kernel

private theorem ok_root_2_11_7_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.r T5_7.l.l suffix8628 = some suffix8661 := by decide +kernel

private theorem ok_root_2_11_7_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.r T5_7.l.r suffix8661 = some suffix8686 := by decide +kernel

private theorem ok_root_2_11_7_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.l T5_7.l.l suffix8686 = some suffix8687 := by decide +kernel

private theorem ok_root_2_11_7_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.l T5_7.l.r suffix8687 = some suffix8688 := by decide +kernel

private theorem ok_root_2_11_7_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.r T5_7.l.l suffix8688 = some suffix8720 := by decide +kernel

private theorem ok_root_2_11_7_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.r T5_7.l.r suffix8720 = some suffix8721 := by decide +kernel

private theorem ok_root_2_11_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.r T4_11.r T5_7.l suffix8432 = some suffix8721 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.l T3_2.r T4_11.r T5_7.l suffix8433 = some suffix8721
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8589)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8440)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8434)
            · exact ok_root_2_11_7_b22_b0
            · exact ok_root_2_11_7_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8436)
            · exact ok_root_2_11_7_b22_b2
            · exact ok_root_2_11_7_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8438)
            · exact ok_root_2_11_7_b22_b4
            · exact ok_root_2_11_7_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
            · exact ok_root_2_11_7_b22_b6
            · exact ok_root_2_11_7_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8534)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8473)
            · exact ok_root_2_11_7_b22_b8
            · exact ok_root_2_11_7_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8507)
            · exact ok_root_2_11_7_b22_b10
            · exact ok_root_2_11_7_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8535)
            · exact ok_root_2_11_7_b22_b12
            · exact ok_root_2_11_7_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8569)
            · exact ok_root_2_11_7_b22_b14
            · exact ok_root_2_11_7_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8595)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8590)
            · exact ok_root_2_11_7_b22_b16
            · exact ok_root_2_11_7_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8592)
            · exact ok_root_2_11_7_b22_b18
            · exact ok_root_2_11_7_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8594)
            · exact ok_root_2_11_7_b22_b20
            · exact ok_root_2_11_7_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8595)
            · exact ok_root_2_11_7_b22_b22
            · exact ok_root_2_11_7_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8686)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8628)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8627)
            · exact ok_root_2_11_7_b22_b24
            · exact ok_root_2_11_7_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8661)
            · exact ok_root_2_11_7_b22_b26
            · exact ok_root_2_11_7_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8688)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8687)
            · exact ok_root_2_11_7_b22_b28
            · exact ok_root_2_11_7_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8720)
            · exact ok_root_2_11_7_b22_b30
            · exact ok_root_2_11_7_b22_b31

private theorem ok_root_2_11_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.r T4_11.r T5_7.r suffix8721 = some suffix8726 := by decide +kernel

private theorem ok_root_2_11_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.l T4_11.l T5_7.l suffix8726 = some suffix8790 := by decide +kernel

private theorem ok_root_2_11_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.l T4_11.l T5_7.r suffix8790 = some suffix8791 := by decide +kernel

private theorem ok_root_2_11_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.l T4_11.r T5_7.l suffix8791 = some suffix9045 := by decide +kernel

private theorem ok_root_2_11_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.l T4_11.r T5_7.r suffix9045 = some suffix9046 := by decide +kernel

private theorem ok_root_2_11_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.r T4_11.l T5_7.l suffix9046 = some suffix9063 := by decide +kernel

private theorem ok_root_2_11_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.r T4_11.l T5_7.r suffix9063 = some suffix9064 := by decide +kernel

private theorem ok_root_2_11_7_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_11.r.l T5_7.l.l suffix9065 = some suffix9098 := by decide +kernel

private theorem ok_root_2_11_7_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_11.r.l T5_7.l.r suffix9098 = some suffix9099 := by decide +kernel

private theorem ok_root_2_11_7_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_11.r.r T5_7.l.l suffix9099 = some suffix9132 := by decide +kernel

private theorem ok_root_2_11_7_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_11.r.r T5_7.l.r suffix9132 = some suffix9163 := by decide +kernel

private theorem ok_root_2_11_7_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_11.r.l T5_7.l.l suffix9163 = some suffix9195 := by decide +kernel

private theorem ok_root_2_11_7_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_11.r.l T5_7.l.r suffix9195 = some suffix9196 := by decide +kernel

private theorem ok_root_2_11_7_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_11.r.r T5_7.l.l suffix9196 = some suffix9229 := by decide +kernel

private theorem ok_root_2_11_7_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_11.r.r T5_7.l.r suffix9229 = some suffix9261 := by decide +kernel

private theorem ok_root_2_11_7_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_11.r.l T5_7.l.l suffix9261 = some suffix9293 := by decide +kernel

private theorem ok_root_2_11_7_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_11.r.l T5_7.l.r suffix9293 = some suffix9294 := by decide +kernel

private theorem ok_root_2_11_7_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_11.r.r T5_7.l.l suffix9294 = some suffix9325 := by decide +kernel

private theorem ok_root_2_11_7_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_11.r.r T5_7.l.r suffix9325 = some suffix9342 := by decide +kernel

private theorem ok_root_2_11_7_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_11.r.l T5_7.l.l suffix9342 = some suffix9374 := by decide +kernel

private theorem ok_root_2_11_7_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_11.r.l T5_7.l.r suffix9374 = some suffix9375 := by decide +kernel

private theorem ok_root_2_11_7_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_11.r.r T5_7.l.l suffix9375 = some suffix9408 := by decide +kernel

private theorem ok_root_2_11_7_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_11.r.r T5_7.l.r suffix9408 = some suffix9439 := by decide +kernel

private theorem ok_root_2_11_7_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_11.r.l T5_7.l.l suffix9439 = some suffix9472 := by decide +kernel

private theorem ok_root_2_11_7_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_11.r.l T5_7.l.r suffix9472 = some suffix9497 := by decide +kernel

private theorem ok_root_2_11_7_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_11.r.r T5_7.l.l suffix9497 = some suffix9530 := by decide +kernel

private theorem ok_root_2_11_7_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_2.r.l T4_11.r.r T5_7.l.r suffix9530 = some suffix9563 := by decide +kernel

private theorem ok_root_2_11_7_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_11.r.l T5_7.l.l suffix9563 = some suffix9596 := by decide +kernel

private theorem ok_root_2_11_7_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_11.r.l T5_7.l.r suffix9596 = some suffix9597 := by decide +kernel

private theorem ok_root_2_11_7_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_11.r.r T5_7.l.l suffix9597 = some suffix9630 := by decide +kernel

private theorem ok_root_2_11_7_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_2.r.r T4_11.r.r T5_7.l.r suffix9630 = some suffix9663 := by decide +kernel

private theorem ok_root_2_11_7_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_11.r.l T5_7.l.l suffix9663 = some suffix9696 := by decide +kernel

private theorem ok_root_2_11_7_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_11.r.l T5_7.l.r suffix9696 = some suffix9697 := by decide +kernel

private theorem ok_root_2_11_7_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_11.r.r T5_7.l.l suffix9697 = some suffix9730 := by decide +kernel

private theorem ok_root_2_11_7_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_2.r.l T4_11.r.r T5_7.l.r suffix9730 = some suffix9763 := by decide +kernel

private theorem ok_root_2_11_7_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_11.r.l T5_7.l.l suffix9763 = some suffix9796 := by decide +kernel

private theorem ok_root_2_11_7_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_11.r.l T5_7.l.r suffix9796 = some suffix9797 := by decide +kernel

private theorem ok_root_2_11_7_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_11.r.r T5_7.l.l suffix9797 = some suffix9830 := by decide +kernel

private theorem ok_root_2_11_7_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_2.r.r T4_11.r.r T5_7.l.r suffix9830 = some suffix9863 := by decide +kernel

private theorem ok_root_2_11_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.r T4_11.r T5_7.l suffix9064 = some suffix9863 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_2.r T4_11.r T5_7.l suffix9065 = some suffix9863
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9439)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9261)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9163)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9098)
            · exact ok_root_2_11_7_b30_b0
            · exact ok_root_2_11_7_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9132)
            · exact ok_root_2_11_7_b30_b2
            · exact ok_root_2_11_7_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9195)
            · exact ok_root_2_11_7_b30_b4
            · exact ok_root_2_11_7_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9229)
            · exact ok_root_2_11_7_b30_b6
            · exact ok_root_2_11_7_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9293)
            · exact ok_root_2_11_7_b30_b8
            · exact ok_root_2_11_7_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9325)
            · exact ok_root_2_11_7_b30_b10
            · exact ok_root_2_11_7_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9374)
            · exact ok_root_2_11_7_b30_b12
            · exact ok_root_2_11_7_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9408)
            · exact ok_root_2_11_7_b30_b14
            · exact ok_root_2_11_7_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9663)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9472)
            · exact ok_root_2_11_7_b30_b16
            · exact ok_root_2_11_7_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9530)
            · exact ok_root_2_11_7_b30_b18
            · exact ok_root_2_11_7_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9596)
            · exact ok_root_2_11_7_b30_b20
            · exact ok_root_2_11_7_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9630)
            · exact ok_root_2_11_7_b30_b22
            · exact ok_root_2_11_7_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9696)
            · exact ok_root_2_11_7_b30_b24
            · exact ok_root_2_11_7_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9730)
            · exact ok_root_2_11_7_b30_b26
            · exact ok_root_2_11_7_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9796)
            · exact ok_root_2_11_7_b30_b28
            · exact ok_root_2_11_7_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9830)
            · exact ok_root_2_11_7_b30_b30
            · exact ok_root_2_11_7_b30_b31

private theorem ok_root_2_11_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.r T4_11.r T5_7.r suffix9863 = some suffix9876 := by decide +kernel

private theorem ok_root_2_11_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_2.v).add T4_11.v).add T5_7.v) T1_2 T2_3 T3_2 T4_11 T5_7 suffix7858 = some suffix9876 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_3 T3_2 T4_11 T5_7 suffix7859 = some suffix9876
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8145)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8045)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7958)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7866)
            · exact ok_root_2_11_7_b0
            · exact ok_root_2_11_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7957)
            · exact ok_root_2_11_7_b2
            · exact ok_root_2_11_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7961)
            · exact ok_root_2_11_7_b4
            · exact ok_root_2_11_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8043)
            · exact ok_root_2_11_7_b6
            · exact ok_root_2_11_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8049)
            · exact ok_root_2_11_7_b8
            · exact ok_root_2_11_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8066)
            · exact ok_root_2_11_7_b10
            · exact ok_root_2_11_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8067)
            · exact ok_root_2_11_7_b12
            · exact ok_root_2_11_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8142)
            · exact ok_root_2_11_7_b14
            · exact ok_root_2_11_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8726)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8218)
            · exact ok_root_2_11_7_b16
            · exact ok_root_2_11_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8420)
            · exact ok_root_2_11_7_b18
            · exact ok_root_2_11_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8432)
            · exact ok_root_2_11_7_b20
            · exact ok_root_2_11_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8721)
            · exact ok_root_2_11_7_b22
            · exact ok_root_2_11_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9046)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8790)
            · exact ok_root_2_11_7_b24
            · exact ok_root_2_11_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9045)
            · exact ok_root_2_11_7_b26
            · exact ok_root_2_11_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9063)
            · exact ok_root_2_11_7_b28
            · exact ok_root_2_11_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9863)
            · exact ok_root_2_11_7_b30
            · exact ok_root_2_11_7_b31

private theorem ok_root_2_11_8 : run_root_2_11 T5_8 suffix9876 = some suffix9877 := by decide +kernel

private theorem ok_root_2_11_9 : run_root_2_11 T5_9 suffix9877 = some suffix9877 := by decide +kernel

private theorem ok_root_2_11_10 : run_root_2_11 T5_10 suffix9877 = some suffix9877 := by decide +kernel

private theorem ok_root_2_11_11 : run_root_2_11 T5_11 suffix9877 = some suffix9877 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix2658 = some suffix9877 := by
  have h12 : allH [] run_root_2_11 suffix9877 = some suffix9877 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix240 = some suffix9877 := by
  have h12 : allH [] run_root_2 suffix9877 = some suffix9877 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_3.v).add T3_3.v).add v.v) T1_2 T2_3 T3_3 v L5

private noncomputable def run_root_3_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_3.v).add T4_0.v).add v.v) T1_2 T2_3 T3_3 T4_0 v

private theorem ok_root_3_0_0 : run_root_3_0 T5_0 suffix9877 = some suffix9877 := by decide +kernel

private theorem ok_root_3_0_1 : run_root_3_0 T5_1 suffix9877 = some suffix9877 := by decide +kernel

private theorem ok_root_3_0_2 : run_root_3_0 T5_2 suffix9877 = some suffix9877 := by decide +kernel

private theorem ok_root_3_0_3 : run_root_3_0 T5_3 suffix9877 = some suffix9877 := by decide +kernel

private theorem ok_root_3_0_4 : run_root_3_0 T5_4 suffix9877 = some suffix9877 := by decide +kernel

private theorem ok_root_3_0_5 : run_root_3_0 T5_5 suffix9877 = some suffix9878 := by decide +kernel

private theorem ok_root_3_0_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.l T4_0.l T5_6.l suffix9879 = some suffix9879 := by decide +kernel

private theorem ok_root_3_0_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.l T4_0.l T5_6.r suffix9879 = some suffix9880 := by decide +kernel

private theorem ok_root_3_0_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.l T4_0.r T5_6.l suffix9880 = some suffix9880 := by decide +kernel

private theorem ok_root_3_0_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.l T4_0.r T5_6.r suffix9880 = some suffix9881 := by decide +kernel

private theorem ok_root_3_0_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.r T4_0.l T5_6.l suffix9881 = some suffix9881 := by decide +kernel

private theorem ok_root_3_0_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.r T4_0.l T5_6.r suffix9881 = some suffix9881 := by decide +kernel

private theorem ok_root_3_0_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.r T4_0.r T5_6.l suffix9881 = some suffix9881 := by decide +kernel

private theorem ok_root_3_0_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.r T4_0.r T5_6.r suffix9881 = some suffix9881 := by decide +kernel

private theorem ok_root_3_0_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.l T4_0.l T5_6.l suffix9881 = some suffix9882 := by decide +kernel

private theorem ok_root_3_0_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.l T4_0.l T5_6.r suffix9882 = some suffix9897 := by decide +kernel

private theorem ok_root_3_0_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.l T4_0.r T5_6.l suffix9897 = some suffix9897 := by decide +kernel

private theorem ok_root_3_0_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.l T4_0.r T5_6.r suffix9897 = some suffix9898 := by decide +kernel

private theorem ok_root_3_0_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.r T4_0.l T5_6.l suffix9898 = some suffix9898 := by decide +kernel

private theorem ok_root_3_0_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.r T4_0.l T5_6.r suffix9898 = some suffix9899 := by decide +kernel

private theorem ok_root_3_0_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.r T4_0.r T5_6.l suffix9899 = some suffix9899 := by decide +kernel

private theorem ok_root_3_0_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.r T4_0.r T5_6.r suffix9899 = some suffix9900 := by decide +kernel

private theorem ok_root_3_0_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.l T4_0.l T5_6.l suffix9900 = some suffix9900 := by decide +kernel

private theorem ok_root_3_0_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.l T4_0.l T5_6.r suffix9900 = some suffix9910 := by decide +kernel

private theorem ok_root_3_0_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.l T4_0.r T5_6.l suffix9910 = some suffix9910 := by decide +kernel

private theorem ok_root_3_0_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.l T4_0.r T5_6.r suffix9910 = some suffix9911 := by decide +kernel

private theorem ok_root_3_0_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.r T4_0.l T5_6.l suffix9911 = some suffix9911 := by decide +kernel

private theorem ok_root_3_0_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.r T4_0.l T5_6.r suffix9911 = some suffix9912 := by decide +kernel

private theorem ok_root_3_0_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.r T4_0.r T5_6.l suffix9912 = some suffix9912 := by decide +kernel

private theorem ok_root_3_0_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.r T4_0.r T5_6.r suffix9912 = some suffix9912 := by decide +kernel

private theorem ok_root_3_0_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.l T4_0.l T5_6.l suffix9912 = some suffix9913 := by decide +kernel

private theorem ok_root_3_0_6_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_0.l.l T5_6.r.l suffix9914 = some suffix9915 := by decide +kernel

private theorem ok_root_3_0_6_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_0.l.l T5_6.r.r suffix9915 = some suffix9948 := by decide +kernel

private theorem ok_root_3_0_6_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_0.l.r T5_6.r.l suffix9948 = some suffix9949 := by decide +kernel

private theorem ok_root_3_0_6_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_0.l.r T5_6.r.r suffix9949 = some suffix9974 := by decide +kernel

private theorem ok_root_3_0_6_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_0.l.l T5_6.r.l suffix9974 = some suffix9975 := by decide +kernel

private theorem ok_root_3_0_6_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_0.l.l T5_6.r.r suffix9975 = some suffix9976 := by decide +kernel

private theorem ok_root_3_0_6_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_0.l.r T5_6.r.l suffix9976 = some suffix9977 := by decide +kernel

private theorem ok_root_3_0_6_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_0.l.r T5_6.r.r suffix9977 = some suffix9978 := by decide +kernel

private theorem ok_root_3_0_6_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_0.l.l T5_6.r.l suffix9978 = some suffix9979 := by decide +kernel

private theorem ok_root_3_0_6_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_0.l.l T5_6.r.r suffix9979 = some suffix10012 := by decide +kernel

private theorem ok_root_3_0_6_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_0.l.r T5_6.r.l suffix10012 = some suffix10013 := by decide +kernel

private theorem ok_root_3_0_6_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_0.l.r T5_6.r.r suffix10013 = some suffix10045 := by decide +kernel

private theorem ok_root_3_0_6_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_0.l.l T5_6.r.l suffix10045 = some suffix10046 := by decide +kernel

private theorem ok_root_3_0_6_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_0.l.l T5_6.r.r suffix10046 = some suffix10047 := by decide +kernel

private theorem ok_root_3_0_6_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_0.l.r T5_6.r.l suffix10047 = some suffix10048 := by decide +kernel

private theorem ok_root_3_0_6_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_0.l.r T5_6.r.r suffix10048 = some suffix10049 := by decide +kernel

private theorem ok_root_3_0_6_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_0.l.l T5_6.r.l suffix10049 = some suffix10050 := by decide +kernel

private theorem ok_root_3_0_6_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_0.l.l T5_6.r.r suffix10050 = some suffix10083 := by decide +kernel

private theorem ok_root_3_0_6_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_0.l.r T5_6.r.l suffix10083 = some suffix10084 := by decide +kernel

private theorem ok_root_3_0_6_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_0.l.r T5_6.r.r suffix10084 = some suffix10113 := by decide +kernel

private theorem ok_root_3_0_6_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_0.l.l T5_6.r.l suffix10113 = some suffix10114 := by decide +kernel

private theorem ok_root_3_0_6_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_0.l.l T5_6.r.r suffix10114 = some suffix10115 := by decide +kernel

private theorem ok_root_3_0_6_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_0.l.r T5_6.r.l suffix10115 = some suffix10116 := by decide +kernel

private theorem ok_root_3_0_6_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_0.l.r T5_6.r.r suffix10116 = some suffix10117 := by decide +kernel

private theorem ok_root_3_0_6_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_0.l.l T5_6.r.l suffix10117 = some suffix10118 := by decide +kernel

private theorem ok_root_3_0_6_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_0.l.l T5_6.r.r suffix10118 = some suffix10151 := by decide +kernel

private theorem ok_root_3_0_6_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_0.l.r T5_6.r.l suffix10151 = some suffix10152 := by decide +kernel

private theorem ok_root_3_0_6_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_0.l.r T5_6.r.r suffix10152 = some suffix10185 := by decide +kernel

private theorem ok_root_3_0_6_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_0.l.l T5_6.r.l suffix10185 = some suffix10186 := by decide +kernel

private theorem ok_root_3_0_6_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_0.l.l T5_6.r.r suffix10186 = some suffix10219 := by decide +kernel

private theorem ok_root_3_0_6_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_0.l.r T5_6.r.l suffix10219 = some suffix10220 := by decide +kernel

private theorem ok_root_3_0_6_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_0.l.r T5_6.r.r suffix10220 = some suffix10252 := by decide +kernel

private theorem ok_root_3_0_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.l T4_0.l T5_6.r suffix9913 = some suffix10252 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_3.l T4_0.l T5_6.r suffix9914 = some suffix10252
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10049)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9978)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9915)
            · exact ok_root_3_0_6_b25_b0
            · exact ok_root_3_0_6_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9949)
            · exact ok_root_3_0_6_b25_b2
            · exact ok_root_3_0_6_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9975)
            · exact ok_root_3_0_6_b25_b4
            · exact ok_root_3_0_6_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9977)
            · exact ok_root_3_0_6_b25_b6
            · exact ok_root_3_0_6_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9979)
            · exact ok_root_3_0_6_b25_b8
            · exact ok_root_3_0_6_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10013)
            · exact ok_root_3_0_6_b25_b10
            · exact ok_root_3_0_6_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10046)
            · exact ok_root_3_0_6_b25_b12
            · exact ok_root_3_0_6_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10048)
            · exact ok_root_3_0_6_b25_b14
            · exact ok_root_3_0_6_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10117)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10113)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10050)
            · exact ok_root_3_0_6_b25_b16
            · exact ok_root_3_0_6_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10084)
            · exact ok_root_3_0_6_b25_b18
            · exact ok_root_3_0_6_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10114)
            · exact ok_root_3_0_6_b25_b20
            · exact ok_root_3_0_6_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10116)
            · exact ok_root_3_0_6_b25_b22
            · exact ok_root_3_0_6_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10118)
            · exact ok_root_3_0_6_b25_b24
            · exact ok_root_3_0_6_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10152)
            · exact ok_root_3_0_6_b25_b26
            · exact ok_root_3_0_6_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10186)
            · exact ok_root_3_0_6_b25_b28
            · exact ok_root_3_0_6_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10220)
            · exact ok_root_3_0_6_b25_b30
            · exact ok_root_3_0_6_b25_b31

private theorem ok_root_3_0_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.l T4_0.r T5_6.l suffix10252 = some suffix10252 := by decide +kernel

private theorem ok_root_3_0_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.l T4_0.r T5_6.r suffix10252 = some suffix10262 := by decide +kernel

private theorem ok_root_3_0_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.r T4_0.l T5_6.l suffix10262 = some suffix10263 := by decide +kernel

private theorem ok_root_3_0_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.r T4_0.l T5_6.r suffix10263 = some suffix10274 := by decide +kernel

private theorem ok_root_3_0_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.r T4_0.r T5_6.l suffix10274 = some suffix10274 := by decide +kernel

private theorem ok_root_3_0_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.r T4_0.r T5_6.r suffix10274 = some suffix10277 := by decide +kernel

private theorem ok_root_3_0_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_3.v).add T4_0.v).add T5_6.v) T1_2 T2_3 T3_3 T4_0 T5_6 suffix9878 = some suffix10277 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_3 T3_3 T4_0 T5_6 suffix9879 = some suffix10277
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9900)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9881)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9881)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9879)
            · exact ok_root_3_0_6_b0
            · exact ok_root_3_0_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9880)
            · exact ok_root_3_0_6_b2
            · exact ok_root_3_0_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9881)
            · exact ok_root_3_0_6_b4
            · exact ok_root_3_0_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9881)
            · exact ok_root_3_0_6_b6
            · exact ok_root_3_0_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9898)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9882)
            · exact ok_root_3_0_6_b8
            · exact ok_root_3_0_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9897)
            · exact ok_root_3_0_6_b10
            · exact ok_root_3_0_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9898)
            · exact ok_root_3_0_6_b12
            · exact ok_root_3_0_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9899)
            · exact ok_root_3_0_6_b14
            · exact ok_root_3_0_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9912)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9900)
            · exact ok_root_3_0_6_b16
            · exact ok_root_3_0_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9910)
            · exact ok_root_3_0_6_b18
            · exact ok_root_3_0_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9911)
            · exact ok_root_3_0_6_b20
            · exact ok_root_3_0_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9912)
            · exact ok_root_3_0_6_b22
            · exact ok_root_3_0_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10262)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9913)
            · exact ok_root_3_0_6_b24
            · exact ok_root_3_0_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10252)
            · exact ok_root_3_0_6_b26
            · exact ok_root_3_0_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10263)
            · exact ok_root_3_0_6_b28
            · exact ok_root_3_0_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10274)
            · exact ok_root_3_0_6_b30
            · exact ok_root_3_0_6_b31

private theorem ok_root_3_0_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.l T4_0.l T5_7.l suffix10278 = some suffix10289 := by decide +kernel

private theorem ok_root_3_0_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.l T4_0.l T5_7.r suffix10289 = some suffix10291 := by decide +kernel

private theorem ok_root_3_0_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.l T4_0.r T5_7.l suffix10291 = some suffix10292 := by decide +kernel

private theorem ok_root_3_0_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.l T4_0.r T5_7.r suffix10292 = some suffix10293 := by decide +kernel

private theorem ok_root_3_0_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.r T4_0.l T5_7.l suffix10293 = some suffix10294 := by decide +kernel

private theorem ok_root_3_0_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.r T4_0.l T5_7.r suffix10294 = some suffix10294 := by decide +kernel

private theorem ok_root_3_0_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.r T4_0.r T5_7.l suffix10294 = some suffix10295 := by decide +kernel

private theorem ok_root_3_0_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.r T4_0.r T5_7.r suffix10295 = some suffix10296 := by decide +kernel

private theorem ok_root_3_0_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.l T4_0.l T5_7.l suffix10296 = some suffix10318 := by decide +kernel

private theorem ok_root_3_0_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.l T4_0.l T5_7.r suffix10318 = some suffix10325 := by decide +kernel

private theorem ok_root_3_0_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.l T4_0.r T5_7.l suffix10325 = some suffix10334 := by decide +kernel

private theorem ok_root_3_0_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.l T4_0.r T5_7.r suffix10334 = some suffix10335 := by decide +kernel

private theorem ok_root_3_0_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.r T4_0.l T5_7.l suffix10335 = some suffix10339 := by decide +kernel

private theorem ok_root_3_0_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.r T4_0.l T5_7.r suffix10339 = some suffix10340 := by decide +kernel

private theorem ok_root_3_0_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.r T4_0.r T5_7.l suffix10340 = some suffix10343 := by decide +kernel

private theorem ok_root_3_0_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.r T4_0.r T5_7.r suffix10343 = some suffix10344 := by decide +kernel

private theorem ok_root_3_0_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.l T4_0.l T5_7.l suffix10344 = some suffix10362 := by decide +kernel

private theorem ok_root_3_0_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.l T4_0.l T5_7.r suffix10362 = some suffix10367 := by decide +kernel

private theorem ok_root_3_0_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.l T4_0.r T5_7.l suffix10367 = some suffix10373 := by decide +kernel

private theorem ok_root_3_0_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.l T4_0.r T5_7.r suffix10373 = some suffix10374 := by decide +kernel

private theorem ok_root_3_0_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.r T4_0.l T5_7.l suffix10374 = some suffix10375 := by decide +kernel

private theorem ok_root_3_0_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.r T4_0.l T5_7.r suffix10375 = some suffix10375 := by decide +kernel

private theorem ok_root_3_0_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.r T4_0.r T5_7.l suffix10375 = some suffix10376 := by decide +kernel

private theorem ok_root_3_0_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.r T4_0.r T5_7.r suffix10376 = some suffix10377 := by decide +kernel

private theorem ok_root_3_0_7_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_0.l.l T5_7.l.l suffix10378 = some suffix10411 := by decide +kernel

private theorem ok_root_3_0_7_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_0.l.l T5_7.l.r suffix10411 = some suffix10443 := by decide +kernel

private theorem ok_root_3_0_7_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_0.l.r T5_7.l.l suffix10443 = some suffix10476 := by decide +kernel

private theorem ok_root_3_0_7_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_0.l.r T5_7.l.r suffix10476 = some suffix10509 := by decide +kernel

private theorem ok_root_3_0_7_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_0.l.l T5_7.l.l suffix10509 = some suffix10510 := by decide +kernel

private theorem ok_root_3_0_7_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_0.l.l T5_7.l.r suffix10510 = some suffix10511 := by decide +kernel

private theorem ok_root_3_0_7_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_0.l.r T5_7.l.l suffix10511 = some suffix10534 := by decide +kernel

private theorem ok_root_3_0_7_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_0.l.r T5_7.l.r suffix10534 = some suffix10555 := by decide +kernel

private theorem ok_root_3_0_7_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_0.l.l T5_7.l.l suffix10555 = some suffix10588 := by decide +kernel

private theorem ok_root_3_0_7_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_0.l.l T5_7.l.r suffix10588 = some suffix10621 := by decide +kernel

private theorem ok_root_3_0_7_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_0.l.r T5_7.l.l suffix10621 = some suffix10654 := by decide +kernel

private theorem ok_root_3_0_7_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_0.l.r T5_7.l.r suffix10654 = some suffix10687 := by decide +kernel

private theorem ok_root_3_0_7_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_0.l.l T5_7.l.l suffix10687 = some suffix10720 := by decide +kernel

private theorem ok_root_3_0_7_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_0.l.l T5_7.l.r suffix10720 = some suffix10741 := by decide +kernel

private theorem ok_root_3_0_7_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_0.l.r T5_7.l.l suffix10741 = some suffix10774 := by decide +kernel

private theorem ok_root_3_0_7_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_0.l.r T5_7.l.r suffix10774 = some suffix10805 := by decide +kernel

private theorem ok_root_3_0_7_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_0.l.l T5_7.l.l suffix10805 = some suffix10838 := by decide +kernel

private theorem ok_root_3_0_7_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_0.l.l T5_7.l.r suffix10838 = some suffix10871 := by decide +kernel

private theorem ok_root_3_0_7_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_0.l.r T5_7.l.l suffix10871 = some suffix10904 := by decide +kernel

private theorem ok_root_3_0_7_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_0.l.r T5_7.l.r suffix10904 = some suffix10937 := by decide +kernel

private theorem ok_root_3_0_7_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_0.l.l T5_7.l.l suffix10937 = some suffix10938 := by decide +kernel

private theorem ok_root_3_0_7_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_0.l.l T5_7.l.r suffix10938 = some suffix10939 := by decide +kernel

private theorem ok_root_3_0_7_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_0.l.r T5_7.l.l suffix10939 = some suffix10940 := by decide +kernel

private theorem ok_root_3_0_7_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_0.l.r T5_7.l.r suffix10940 = some suffix10963 := by decide +kernel

private theorem ok_root_3_0_7_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_0.l.l T5_7.l.l suffix10963 = some suffix10996 := by decide +kernel

private theorem ok_root_3_0_7_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_0.l.l T5_7.l.r suffix10996 = some suffix11029 := by decide +kernel

private theorem ok_root_3_0_7_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_0.l.r T5_7.l.l suffix11029 = some suffix11062 := by decide +kernel

private theorem ok_root_3_0_7_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_0.l.r T5_7.l.r suffix11062 = some suffix11095 := by decide +kernel

private theorem ok_root_3_0_7_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_0.l.l T5_7.l.l suffix11095 = some suffix11128 := by decide +kernel

private theorem ok_root_3_0_7_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_0.l.l T5_7.l.r suffix11128 = some suffix11159 := by decide +kernel

private theorem ok_root_3_0_7_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_0.l.r T5_7.l.l suffix11159 = some suffix11192 := by decide +kernel

private theorem ok_root_3_0_7_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_0.l.r T5_7.l.r suffix11192 = some suffix11225 := by decide +kernel

private theorem ok_root_3_0_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.l T4_0.l T5_7.l suffix10377 = some suffix11225 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_3.l T4_0.l T5_7.l suffix10378 = some suffix11225
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10805)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10555)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10411)
            · exact ok_root_3_0_7_b24_b0
            · exact ok_root_3_0_7_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10476)
            · exact ok_root_3_0_7_b24_b2
            · exact ok_root_3_0_7_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10510)
            · exact ok_root_3_0_7_b24_b4
            · exact ok_root_3_0_7_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10534)
            · exact ok_root_3_0_7_b24_b6
            · exact ok_root_3_0_7_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10687)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10588)
            · exact ok_root_3_0_7_b24_b8
            · exact ok_root_3_0_7_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10654)
            · exact ok_root_3_0_7_b24_b10
            · exact ok_root_3_0_7_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10720)
            · exact ok_root_3_0_7_b24_b12
            · exact ok_root_3_0_7_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10774)
            · exact ok_root_3_0_7_b24_b14
            · exact ok_root_3_0_7_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10937)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10838)
            · exact ok_root_3_0_7_b24_b16
            · exact ok_root_3_0_7_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10904)
            · exact ok_root_3_0_7_b24_b18
            · exact ok_root_3_0_7_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10938)
            · exact ok_root_3_0_7_b24_b20
            · exact ok_root_3_0_7_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10940)
            · exact ok_root_3_0_7_b24_b22
            · exact ok_root_3_0_7_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11095)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10996)
            · exact ok_root_3_0_7_b24_b24
            · exact ok_root_3_0_7_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11062)
            · exact ok_root_3_0_7_b24_b26
            · exact ok_root_3_0_7_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11128)
            · exact ok_root_3_0_7_b24_b28
            · exact ok_root_3_0_7_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11192)
            · exact ok_root_3_0_7_b24_b30
            · exact ok_root_3_0_7_b24_b31

private theorem ok_root_3_0_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.l T4_0.l T5_7.r suffix11225 = some suffix11434 := by decide +kernel

private theorem ok_root_3_0_7_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_0.r.l T5_7.l.l suffix11435 = some suffix11449 := by decide +kernel

private theorem ok_root_3_0_7_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_0.r.l T5_7.l.r suffix11449 = some suffix11468 := by decide +kernel

private theorem ok_root_3_0_7_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_0.r.r T5_7.l.l suffix11468 = some suffix11468 := by decide +kernel

private theorem ok_root_3_0_7_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_0.r.r T5_7.l.r suffix11468 = some suffix11469 := by decide +kernel

private theorem ok_root_3_0_7_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_0.r.l T5_7.l.l suffix11469 = some suffix11470 := by decide +kernel

private theorem ok_root_3_0_7_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_0.r.l T5_7.l.r suffix11470 = some suffix11479 := by decide +kernel

private theorem ok_root_3_0_7_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_0.r.r T5_7.l.l suffix11479 = some suffix11479 := by decide +kernel

private theorem ok_root_3_0_7_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_0.r.r T5_7.l.r suffix11479 = some suffix11480 := by decide +kernel

private theorem ok_root_3_0_7_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_0.r.l T5_7.l.l suffix11480 = some suffix11503 := by decide +kernel

private theorem ok_root_3_0_7_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_0.r.l T5_7.l.r suffix11503 = some suffix11530 := by decide +kernel

private theorem ok_root_3_0_7_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_0.r.r T5_7.l.l suffix11530 = some suffix11531 := by decide +kernel

private theorem ok_root_3_0_7_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_0.r.r T5_7.l.r suffix11531 = some suffix11532 := by decide +kernel

private theorem ok_root_3_0_7_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_0.r.l T5_7.l.l suffix11532 = some suffix11554 := by decide +kernel

private theorem ok_root_3_0_7_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_0.r.l T5_7.l.r suffix11554 = some suffix11584 := by decide +kernel

private theorem ok_root_3_0_7_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_0.r.r T5_7.l.l suffix11584 = some suffix11585 := by decide +kernel

private theorem ok_root_3_0_7_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_0.r.r T5_7.l.r suffix11585 = some suffix11586 := by decide +kernel

private theorem ok_root_3_0_7_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_0.r.l T5_7.l.l suffix11586 = some suffix11605 := by decide +kernel

private theorem ok_root_3_0_7_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_0.r.l T5_7.l.r suffix11605 = some suffix11625 := by decide +kernel

private theorem ok_root_3_0_7_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_0.r.r T5_7.l.l suffix11625 = some suffix11626 := by decide +kernel

private theorem ok_root_3_0_7_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_0.r.r T5_7.l.r suffix11626 = some suffix11627 := by decide +kernel

private theorem ok_root_3_0_7_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_0.r.l T5_7.l.l suffix11627 = some suffix11628 := by decide +kernel

private theorem ok_root_3_0_7_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_0.r.l T5_7.l.r suffix11628 = some suffix11640 := by decide +kernel

private theorem ok_root_3_0_7_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_0.r.r T5_7.l.l suffix11640 = some suffix11640 := by decide +kernel

private theorem ok_root_3_0_7_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_0.r.r T5_7.l.r suffix11640 = some suffix11641 := by decide +kernel

private theorem ok_root_3_0_7_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_0.r.l T5_7.l.l suffix11641 = some suffix11674 := by decide +kernel

private theorem ok_root_3_0_7_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_0.r.l T5_7.l.r suffix11674 = some suffix11707 := by decide +kernel

private theorem ok_root_3_0_7_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_0.r.r T5_7.l.l suffix11707 = some suffix11708 := by decide +kernel

private theorem ok_root_3_0_7_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_0.r.r T5_7.l.r suffix11708 = some suffix11709 := by decide +kernel

private theorem ok_root_3_0_7_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_0.r.l T5_7.l.l suffix11709 = some suffix11740 := by decide +kernel

private theorem ok_root_3_0_7_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_0.r.l T5_7.l.r suffix11740 = some suffix11773 := by decide +kernel

private theorem ok_root_3_0_7_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_0.r.r T5_7.l.l suffix11773 = some suffix11774 := by decide +kernel

private theorem ok_root_3_0_7_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_0.r.r T5_7.l.r suffix11774 = some suffix11785 := by decide +kernel

private theorem ok_root_3_0_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.l T4_0.r T5_7.l suffix11434 = some suffix11785 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_3.l T4_0.r T5_7.l suffix11435 = some suffix11785
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11586)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11480)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11449)
            · exact ok_root_3_0_7_b26_b0
            · exact ok_root_3_0_7_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11468)
            · exact ok_root_3_0_7_b26_b2
            · exact ok_root_3_0_7_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11470)
            · exact ok_root_3_0_7_b26_b4
            · exact ok_root_3_0_7_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11479)
            · exact ok_root_3_0_7_b26_b6
            · exact ok_root_3_0_7_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11503)
            · exact ok_root_3_0_7_b26_b8
            · exact ok_root_3_0_7_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11531)
            · exact ok_root_3_0_7_b26_b10
            · exact ok_root_3_0_7_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11554)
            · exact ok_root_3_0_7_b26_b12
            · exact ok_root_3_0_7_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11585)
            · exact ok_root_3_0_7_b26_b14
            · exact ok_root_3_0_7_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11641)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11605)
            · exact ok_root_3_0_7_b26_b16
            · exact ok_root_3_0_7_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11626)
            · exact ok_root_3_0_7_b26_b18
            · exact ok_root_3_0_7_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11628)
            · exact ok_root_3_0_7_b26_b20
            · exact ok_root_3_0_7_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11640)
            · exact ok_root_3_0_7_b26_b22
            · exact ok_root_3_0_7_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11709)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11674)
            · exact ok_root_3_0_7_b26_b24
            · exact ok_root_3_0_7_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11708)
            · exact ok_root_3_0_7_b26_b26
            · exact ok_root_3_0_7_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11740)
            · exact ok_root_3_0_7_b26_b28
            · exact ok_root_3_0_7_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11774)
            · exact ok_root_3_0_7_b26_b30
            · exact ok_root_3_0_7_b26_b31

private theorem ok_root_3_0_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.l T4_0.r T5_7.r suffix11785 = some suffix11896 := by decide +kernel

private theorem ok_root_3_0_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.r T4_0.l T5_7.l suffix11896 = some suffix11965 := by decide +kernel

private theorem ok_root_3_0_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.r T4_0.l T5_7.r suffix11965 = some suffix11970 := by decide +kernel

private theorem ok_root_3_0_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.r T4_0.r T5_7.l suffix11970 = some suffix12043 := by decide +kernel

private theorem ok_root_3_0_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.r T4_0.r T5_7.r suffix12043 = some suffix12064 := by decide +kernel

private theorem ok_root_3_0_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_3.v).add T4_0.v).add T5_7.v) T1_2 T2_3 T3_3 T4_0 T5_7 suffix10277 = some suffix12064 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_3 T3_3 T4_0 T5_7 suffix10278 = some suffix12064
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10344)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10296)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10293)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10289)
            · exact ok_root_3_0_7_b0
            · exact ok_root_3_0_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10292)
            · exact ok_root_3_0_7_b2
            · exact ok_root_3_0_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10294)
            · exact ok_root_3_0_7_b4
            · exact ok_root_3_0_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10295)
            · exact ok_root_3_0_7_b6
            · exact ok_root_3_0_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10318)
            · exact ok_root_3_0_7_b8
            · exact ok_root_3_0_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10334)
            · exact ok_root_3_0_7_b10
            · exact ok_root_3_0_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10339)
            · exact ok_root_3_0_7_b12
            · exact ok_root_3_0_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10343)
            · exact ok_root_3_0_7_b14
            · exact ok_root_3_0_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10377)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10374)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10362)
            · exact ok_root_3_0_7_b16
            · exact ok_root_3_0_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10373)
            · exact ok_root_3_0_7_b18
            · exact ok_root_3_0_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10375)
            · exact ok_root_3_0_7_b20
            · exact ok_root_3_0_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10376)
            · exact ok_root_3_0_7_b22
            · exact ok_root_3_0_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11896)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11225)
            · exact ok_root_3_0_7_b24
            · exact ok_root_3_0_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11785)
            · exact ok_root_3_0_7_b26
            · exact ok_root_3_0_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11965)
            · exact ok_root_3_0_7_b28
            · exact ok_root_3_0_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12043)
            · exact ok_root_3_0_7_b30
            · exact ok_root_3_0_7_b31

private theorem ok_root_3_0_8 : run_root_3_0 T5_8 suffix12064 = some suffix12070 := by decide +kernel

private theorem ok_root_3_0_9 : run_root_3_0 T5_9 suffix12070 = some suffix12070 := by decide +kernel

private theorem ok_root_3_0_10 : run_root_3_0 T5_10 suffix12070 = some suffix12070 := by decide +kernel

private theorem ok_root_3_0_11 : run_root_3_0 T5_11 suffix12070 = some suffix12070 := by decide +kernel

private theorem ok_root_3_0 : run_root_3 T4_0 suffix9877 = some suffix12070 := by
  have h12 : allH [] run_root_3_0 suffix12070 = some suffix12070 := rfl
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

private theorem ok_root_3_1 : run_root_3 T4_1 suffix12070 = some suffix12083 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix12083 = some suffix12083 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix12083 = some suffix12083 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix12083 = some suffix12083 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix12083 = some suffix12083 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix12083 = some suffix12083 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix12083 = some suffix12083 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix12083 = some suffix12083 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix12083 = some suffix12083 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix12083 = some suffix12086 := by decide +kernel

private noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_3.v).add T4_11.v).add v.v) T1_2 T2_3 T3_3 T4_11 v

private theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix12086 = some suffix12086 := by decide +kernel

private theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix12086 = some suffix12086 := by decide +kernel

private theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix12086 = some suffix12086 := by decide +kernel

private theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix12086 = some suffix12086 := by decide +kernel

private theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix12086 = some suffix12086 := by decide +kernel

private theorem ok_root_3_11_5 : run_root_3_11 T5_5 suffix12086 = some suffix12089 := by decide +kernel

private theorem ok_root_3_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.l T4_11.l T5_6.l suffix12090 = some suffix12091 := by decide +kernel

private theorem ok_root_3_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.l T4_11.l T5_6.r suffix12091 = some suffix12092 := by decide +kernel

private theorem ok_root_3_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.l T4_11.r T5_6.l suffix12092 = some suffix12093 := by decide +kernel

private theorem ok_root_3_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.l T4_11.r T5_6.r suffix12093 = some suffix12094 := by decide +kernel

private theorem ok_root_3_11_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.r T4_11.l T5_6.l suffix12094 = some suffix12094 := by decide +kernel

private theorem ok_root_3_11_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.r T4_11.l T5_6.r suffix12094 = some suffix12094 := by decide +kernel

private theorem ok_root_3_11_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.r T4_11.r T5_6.l suffix12094 = some suffix12094 := by decide +kernel

private theorem ok_root_3_11_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.r T4_11.r T5_6.r suffix12094 = some suffix12094 := by decide +kernel

private theorem ok_root_3_11_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.l T4_11.l T5_6.l suffix12094 = some suffix12095 := by decide +kernel

private theorem ok_root_3_11_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.l T4_11.l T5_6.r suffix12095 = some suffix12096 := by decide +kernel

private theorem ok_root_3_11_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.l T4_11.r T5_6.l suffix12096 = some suffix12097 := by decide +kernel

private theorem ok_root_3_11_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.l T4_11.r T5_6.r suffix12097 = some suffix12111 := by decide +kernel

private theorem ok_root_3_11_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.r T4_11.l T5_6.l suffix12111 = some suffix12111 := by decide +kernel

private theorem ok_root_3_11_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.r T4_11.l T5_6.r suffix12111 = some suffix12111 := by decide +kernel

private theorem ok_root_3_11_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.r T4_11.r T5_6.l suffix12111 = some suffix12111 := by decide +kernel

private theorem ok_root_3_11_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.r T4_11.r T5_6.r suffix12111 = some suffix12112 := by decide +kernel

private theorem ok_root_3_11_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.l T4_11.l T5_6.l suffix12112 = some suffix12113 := by decide +kernel

private theorem ok_root_3_11_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.l T4_11.l T5_6.r suffix12113 = some suffix12114 := by decide +kernel

private theorem ok_root_3_11_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.l T4_11.r T5_6.l suffix12114 = some suffix12115 := by decide +kernel

private theorem ok_root_3_11_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.l T4_11.r T5_6.r suffix12115 = some suffix12126 := by decide +kernel

private theorem ok_root_3_11_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.r T4_11.l T5_6.l suffix12126 = some suffix12126 := by decide +kernel

private theorem ok_root_3_11_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.r T4_11.l T5_6.r suffix12126 = some suffix12126 := by decide +kernel

private theorem ok_root_3_11_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.r T4_11.r T5_6.l suffix12126 = some suffix12126 := by decide +kernel

private theorem ok_root_3_11_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.r T4_11.r T5_6.r suffix12126 = some suffix12126 := by decide +kernel

private theorem ok_root_3_11_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.l T4_11.l T5_6.l suffix12126 = some suffix12127 := by decide +kernel

private theorem ok_root_3_11_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.l T4_11.l T5_6.r suffix12127 = some suffix12138 := by decide +kernel

private theorem ok_root_3_11_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.l T4_11.r T5_6.l suffix12138 = some suffix12152 := by decide +kernel

private theorem ok_root_3_11_6_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.l suffix12153 = some suffix12154 := by decide +kernel

private theorem ok_root_3_11_6_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.r suffix12154 = some suffix12155 := by decide +kernel

private theorem ok_root_3_11_6_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.l suffix12155 = some suffix12156 := by decide +kernel

private theorem ok_root_3_11_6_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.r suffix12156 = some suffix12157 := by decide +kernel

private theorem ok_root_3_11_6_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.l suffix12157 = some suffix12158 := by decide +kernel

private theorem ok_root_3_11_6_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.r suffix12158 = some suffix12159 := by decide +kernel

private theorem ok_root_3_11_6_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.l suffix12159 = some suffix12160 := by decide +kernel

private theorem ok_root_3_11_6_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.r suffix12160 = some suffix12161 := by decide +kernel

private theorem ok_root_3_11_6_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.l suffix12161 = some suffix12162 := by decide +kernel

private theorem ok_root_3_11_6_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.r suffix12162 = some suffix12163 := by decide +kernel

private theorem ok_root_3_11_6_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.l suffix12163 = some suffix12164 := by decide +kernel

private theorem ok_root_3_11_6_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.r suffix12164 = some suffix12197 := by decide +kernel

private theorem ok_root_3_11_6_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.l suffix12197 = some suffix12198 := by decide +kernel

private theorem ok_root_3_11_6_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.r suffix12198 = some suffix12199 := by decide +kernel

private theorem ok_root_3_11_6_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.l suffix12199 = some suffix12200 := by decide +kernel

private theorem ok_root_3_11_6_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.r suffix12200 = some suffix12201 := by decide +kernel

private theorem ok_root_3_11_6_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.l suffix12201 = some suffix12202 := by decide +kernel

private theorem ok_root_3_11_6_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.r suffix12202 = some suffix12203 := by decide +kernel

private theorem ok_root_3_11_6_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.l suffix12203 = some suffix12204 := by decide +kernel

private theorem ok_root_3_11_6_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.r suffix12204 = some suffix12237 := by decide +kernel

private theorem ok_root_3_11_6_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.l suffix12237 = some suffix12238 := by decide +kernel

private theorem ok_root_3_11_6_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.r suffix12238 = some suffix12239 := by decide +kernel

private theorem ok_root_3_11_6_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.l suffix12239 = some suffix12240 := by decide +kernel

private theorem ok_root_3_11_6_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.r suffix12240 = some suffix12241 := by decide +kernel

private theorem ok_root_3_11_6_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.l suffix12241 = some suffix12274 := by decide +kernel

private theorem ok_root_3_11_6_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.r suffix12274 = some suffix12307 := by decide +kernel

private theorem ok_root_3_11_6_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.l suffix12307 = some suffix12340 := by decide +kernel

private theorem ok_root_3_11_6_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.r suffix12340 = some suffix12373 := by decide +kernel

private theorem ok_root_3_11_6_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.l suffix12373 = some suffix12374 := by decide +kernel

private theorem ok_root_3_11_6_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.r suffix12374 = some suffix12375 := by decide +kernel

private theorem ok_root_3_11_6_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.l suffix12375 = some suffix12376 := by decide +kernel

private theorem ok_root_3_11_6_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.r suffix12376 = some suffix12409 := by decide +kernel

private theorem ok_root_3_11_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.l T4_11.r T5_6.r suffix12152 = some suffix12409 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_3.l T4_11.r T5_6.r suffix12153 = some suffix12409
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12201)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12161)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12154)
            · exact ok_root_3_11_6_b27_b0
            · exact ok_root_3_11_6_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12156)
            · exact ok_root_3_11_6_b27_b2
            · exact ok_root_3_11_6_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12158)
            · exact ok_root_3_11_6_b27_b4
            · exact ok_root_3_11_6_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12160)
            · exact ok_root_3_11_6_b27_b6
            · exact ok_root_3_11_6_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12197)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12162)
            · exact ok_root_3_11_6_b27_b8
            · exact ok_root_3_11_6_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12164)
            · exact ok_root_3_11_6_b27_b10
            · exact ok_root_3_11_6_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12198)
            · exact ok_root_3_11_6_b27_b12
            · exact ok_root_3_11_6_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12200)
            · exact ok_root_3_11_6_b27_b14
            · exact ok_root_3_11_6_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12241)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12237)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12202)
            · exact ok_root_3_11_6_b27_b16
            · exact ok_root_3_11_6_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
            · exact ok_root_3_11_6_b27_b18
            · exact ok_root_3_11_6_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12238)
            · exact ok_root_3_11_6_b27_b20
            · exact ok_root_3_11_6_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12240)
            · exact ok_root_3_11_6_b27_b22
            · exact ok_root_3_11_6_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12274)
            · exact ok_root_3_11_6_b27_b24
            · exact ok_root_3_11_6_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12340)
            · exact ok_root_3_11_6_b27_b26
            · exact ok_root_3_11_6_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12374)
            · exact ok_root_3_11_6_b27_b28
            · exact ok_root_3_11_6_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12376)
            · exact ok_root_3_11_6_b27_b30
            · exact ok_root_3_11_6_b27_b31

private theorem ok_root_3_11_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.r T4_11.l T5_6.l suffix12409 = some suffix12409 := by decide +kernel

private theorem ok_root_3_11_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.r T4_11.l T5_6.r suffix12409 = some suffix12409 := by decide +kernel

private theorem ok_root_3_11_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.r T4_11.r T5_6.l suffix12409 = some suffix12410 := by decide +kernel

private theorem ok_root_3_11_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.r T4_11.r T5_6.r suffix12410 = some suffix12415 := by decide +kernel

private theorem ok_root_3_11_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_3.v).add T4_11.v).add T5_6.v) T1_2 T2_3 T3_3 T4_11 T5_6 suffix12089 = some suffix12415 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_3 T3_3 T4_11 T5_6 suffix12090 = some suffix12415
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12112)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12091)
            · exact ok_root_3_11_6_b0
            · exact ok_root_3_11_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12093)
            · exact ok_root_3_11_6_b2
            · exact ok_root_3_11_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12094)
            · exact ok_root_3_11_6_b4
            · exact ok_root_3_11_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12094)
            · exact ok_root_3_11_6_b6
            · exact ok_root_3_11_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12095)
            · exact ok_root_3_11_6_b8
            · exact ok_root_3_11_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12097)
            · exact ok_root_3_11_6_b10
            · exact ok_root_3_11_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
            · exact ok_root_3_11_6_b12
            · exact ok_root_3_11_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
            · exact ok_root_3_11_6_b14
            · exact ok_root_3_11_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12126)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12113)
            · exact ok_root_3_11_6_b16
            · exact ok_root_3_11_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12115)
            · exact ok_root_3_11_6_b18
            · exact ok_root_3_11_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12126)
            · exact ok_root_3_11_6_b20
            · exact ok_root_3_11_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12126)
            · exact ok_root_3_11_6_b22
            · exact ok_root_3_11_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12127)
            · exact ok_root_3_11_6_b24
            · exact ok_root_3_11_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12152)
            · exact ok_root_3_11_6_b26
            · exact ok_root_3_11_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12409)
            · exact ok_root_3_11_6_b28
            · exact ok_root_3_11_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12410)
            · exact ok_root_3_11_6_b30
            · exact ok_root_3_11_6_b31

private theorem ok_root_3_11_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.l T4_11.l T5_7.l suffix12416 = some suffix12416 := by decide +kernel

private theorem ok_root_3_11_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.l T4_11.l T5_7.r suffix12416 = some suffix12416 := by decide +kernel

private theorem ok_root_3_11_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.l T4_11.r T5_7.l suffix12416 = some suffix12421 := by decide +kernel

private theorem ok_root_3_11_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.l T4_11.r T5_7.r suffix12421 = some suffix12421 := by decide +kernel

private theorem ok_root_3_11_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.r T4_11.l T5_7.l suffix12421 = some suffix12421 := by decide +kernel

private theorem ok_root_3_11_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.r T4_11.l T5_7.r suffix12421 = some suffix12421 := by decide +kernel

private theorem ok_root_3_11_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.r T4_11.r T5_7.l suffix12421 = some suffix12421 := by decide +kernel

private theorem ok_root_3_11_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.r T4_11.r T5_7.r suffix12421 = some suffix12421 := by decide +kernel

private theorem ok_root_3_11_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.l T4_11.l T5_7.l suffix12421 = some suffix12421 := by decide +kernel

private theorem ok_root_3_11_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.l T4_11.l T5_7.r suffix12421 = some suffix12421 := by decide +kernel

private theorem ok_root_3_11_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.l T4_11.r T5_7.l suffix12421 = some suffix12431 := by decide +kernel

private theorem ok_root_3_11_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.l T4_11.r T5_7.r suffix12431 = some suffix12432 := by decide +kernel

private theorem ok_root_3_11_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.r T4_11.l T5_7.l suffix12432 = some suffix12432 := by decide +kernel

private theorem ok_root_3_11_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.r T4_11.l T5_7.r suffix12432 = some suffix12432 := by decide +kernel

private theorem ok_root_3_11_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.r T4_11.r T5_7.l suffix12432 = some suffix12433 := by decide +kernel

private theorem ok_root_3_11_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.r T4_11.r T5_7.r suffix12433 = some suffix12433 := by decide +kernel

private theorem ok_root_3_11_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.l T4_11.l T5_7.l suffix12433 = some suffix12433 := by decide +kernel

private theorem ok_root_3_11_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.l T4_11.l T5_7.r suffix12433 = some suffix12433 := by decide +kernel

private theorem ok_root_3_11_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.l T4_11.r T5_7.l suffix12433 = some suffix12442 := by decide +kernel

private theorem ok_root_3_11_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.l T4_11.r T5_7.r suffix12442 = some suffix12443 := by decide +kernel

private theorem ok_root_3_11_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.r T4_11.l T5_7.l suffix12443 = some suffix12443 := by decide +kernel

private theorem ok_root_3_11_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.r T4_11.l T5_7.r suffix12443 = some suffix12443 := by decide +kernel

private theorem ok_root_3_11_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.r T4_11.r T5_7.l suffix12443 = some suffix12443 := by decide +kernel

private theorem ok_root_3_11_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.r T4_11.r T5_7.r suffix12443 = some suffix12443 := by decide +kernel

private theorem ok_root_3_11_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.l T4_11.l T5_7.l suffix12443 = some suffix12446 := by decide +kernel

private theorem ok_root_3_11_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.l T4_11.l T5_7.r suffix12446 = some suffix12446 := by decide +kernel

private theorem ok_root_3_11_7_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.l T5_7.l.l suffix12447 = some suffix12448 := by decide +kernel

private theorem ok_root_3_11_7_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.l T5_7.l.r suffix12448 = some suffix12449 := by decide +kernel

private theorem ok_root_3_11_7_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.r T5_7.l.l suffix12449 = some suffix12482 := by decide +kernel

private theorem ok_root_3_11_7_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.r T5_7.l.r suffix12482 = some suffix12502 := by decide +kernel

private theorem ok_root_3_11_7_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.l T5_7.l.l suffix12502 = some suffix12503 := by decide +kernel

private theorem ok_root_3_11_7_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.l T5_7.l.r suffix12503 = some suffix12503 := by decide +kernel

private theorem ok_root_3_11_7_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.r T5_7.l.l suffix12503 = some suffix12504 := by decide +kernel

private theorem ok_root_3_11_7_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.r T5_7.l.r suffix12504 = some suffix12505 := by decide +kernel

private theorem ok_root_3_11_7_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.l T5_7.l.l suffix12505 = some suffix12506 := by decide +kernel

private theorem ok_root_3_11_7_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.l T5_7.l.r suffix12506 = some suffix12507 := by decide +kernel

private theorem ok_root_3_11_7_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.r T5_7.l.l suffix12507 = some suffix12540 := by decide +kernel

private theorem ok_root_3_11_7_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.r T5_7.l.r suffix12540 = some suffix12563 := by decide +kernel

private theorem ok_root_3_11_7_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.l T5_7.l.l suffix12563 = some suffix12564 := by decide +kernel

private theorem ok_root_3_11_7_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.l T5_7.l.r suffix12564 = some suffix12564 := by decide +kernel

private theorem ok_root_3_11_7_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.r T5_7.l.l suffix12564 = some suffix12565 := by decide +kernel

private theorem ok_root_3_11_7_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.r T5_7.l.r suffix12565 = some suffix12566 := by decide +kernel

private theorem ok_root_3_11_7_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.l T5_7.l.l suffix12566 = some suffix12567 := by decide +kernel

private theorem ok_root_3_11_7_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.l T5_7.l.r suffix12567 = some suffix12568 := by decide +kernel

private theorem ok_root_3_11_7_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.r T5_7.l.l suffix12568 = some suffix12601 := by decide +kernel

private theorem ok_root_3_11_7_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.r T5_7.l.r suffix12601 = some suffix12624 := by decide +kernel

private theorem ok_root_3_11_7_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.l T5_7.l.l suffix12624 = some suffix12625 := by decide +kernel

private theorem ok_root_3_11_7_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.l T5_7.l.r suffix12625 = some suffix12625 := by decide +kernel

private theorem ok_root_3_11_7_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.r T5_7.l.l suffix12625 = some suffix12626 := by decide +kernel

private theorem ok_root_3_11_7_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.r T5_7.l.r suffix12626 = some suffix12627 := by decide +kernel

private theorem ok_root_3_11_7_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.l T5_7.l.l suffix12627 = some suffix12628 := by decide +kernel

private theorem ok_root_3_11_7_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.l T5_7.l.r suffix12628 = some suffix12629 := by decide +kernel

private theorem ok_root_3_11_7_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.r T5_7.l.l suffix12629 = some suffix12662 := by decide +kernel

private theorem ok_root_3_11_7_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.r T5_7.l.r suffix12662 = some suffix12695 := by decide +kernel

private theorem ok_root_3_11_7_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.l T5_7.l.l suffix12695 = some suffix12696 := by decide +kernel

private theorem ok_root_3_11_7_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.l T5_7.l.r suffix12696 = some suffix12696 := by decide +kernel

private theorem ok_root_3_11_7_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.r T5_7.l.l suffix12696 = some suffix12727 := by decide +kernel

private theorem ok_root_3_11_7_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.r T5_7.l.r suffix12727 = some suffix12728 := by decide +kernel

private theorem ok_root_3_11_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.l T4_11.r T5_7.l suffix12446 = some suffix12728 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_3.l T4_11.r T5_7.l suffix12447 = some suffix12728
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12566)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12505)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12448)
            · exact ok_root_3_11_7_b26_b0
            · exact ok_root_3_11_7_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12482)
            · exact ok_root_3_11_7_b26_b2
            · exact ok_root_3_11_7_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12503)
            · exact ok_root_3_11_7_b26_b4
            · exact ok_root_3_11_7_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12504)
            · exact ok_root_3_11_7_b26_b6
            · exact ok_root_3_11_7_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12506)
            · exact ok_root_3_11_7_b26_b8
            · exact ok_root_3_11_7_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12540)
            · exact ok_root_3_11_7_b26_b10
            · exact ok_root_3_11_7_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12564)
            · exact ok_root_3_11_7_b26_b12
            · exact ok_root_3_11_7_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12565)
            · exact ok_root_3_11_7_b26_b14
            · exact ok_root_3_11_7_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12627)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12624)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12567)
            · exact ok_root_3_11_7_b26_b16
            · exact ok_root_3_11_7_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12601)
            · exact ok_root_3_11_7_b26_b18
            · exact ok_root_3_11_7_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12625)
            · exact ok_root_3_11_7_b26_b20
            · exact ok_root_3_11_7_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12626)
            · exact ok_root_3_11_7_b26_b22
            · exact ok_root_3_11_7_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12628)
            · exact ok_root_3_11_7_b26_b24
            · exact ok_root_3_11_7_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12662)
            · exact ok_root_3_11_7_b26_b26
            · exact ok_root_3_11_7_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12696)
            · exact ok_root_3_11_7_b26_b28
            · exact ok_root_3_11_7_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12727)
            · exact ok_root_3_11_7_b26_b30
            · exact ok_root_3_11_7_b26_b31

private theorem ok_root_3_11_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.l T4_11.r T5_7.r suffix12728 = some suffix12734 := by decide +kernel

private theorem ok_root_3_11_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.r T4_11.l T5_7.l suffix12734 = some suffix12734 := by decide +kernel

private theorem ok_root_3_11_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.r T4_11.l T5_7.r suffix12734 = some suffix12734 := by decide +kernel

private theorem ok_root_3_11_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.r T4_11.r T5_7.l suffix12734 = some suffix12738 := by decide +kernel

private theorem ok_root_3_11_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.r T4_11.r T5_7.r suffix12738 = some suffix12738 := by decide +kernel

private theorem ok_root_3_11_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_3.v).add T4_11.v).add T5_7.v) T1_2 T2_3 T3_3 T4_11 T5_7 suffix12415 = some suffix12738 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_3 T3_3 T4_11 T5_7 suffix12416 = some suffix12738
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12416)
            · exact ok_root_3_11_7_b0
            · exact ok_root_3_11_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
            · exact ok_root_3_11_7_b2
            · exact ok_root_3_11_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
            · exact ok_root_3_11_7_b4
            · exact ok_root_3_11_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
            · exact ok_root_3_11_7_b6
            · exact ok_root_3_11_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
            · exact ok_root_3_11_7_b8
            · exact ok_root_3_11_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12431)
            · exact ok_root_3_11_7_b10
            · exact ok_root_3_11_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12432)
            · exact ok_root_3_11_7_b12
            · exact ok_root_3_11_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
            · exact ok_root_3_11_7_b14
            · exact ok_root_3_11_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12443)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12443)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
            · exact ok_root_3_11_7_b16
            · exact ok_root_3_11_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12442)
            · exact ok_root_3_11_7_b18
            · exact ok_root_3_11_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12443)
            · exact ok_root_3_11_7_b20
            · exact ok_root_3_11_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12443)
            · exact ok_root_3_11_7_b22
            · exact ok_root_3_11_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12734)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12446)
            · exact ok_root_3_11_7_b24
            · exact ok_root_3_11_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12728)
            · exact ok_root_3_11_7_b26
            · exact ok_root_3_11_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12734)
            · exact ok_root_3_11_7_b28
            · exact ok_root_3_11_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12738)
            · exact ok_root_3_11_7_b30
            · exact ok_root_3_11_7_b31

private theorem ok_root_3_11_8 : run_root_3_11 T5_8 suffix12738 = some suffix12739 := by decide +kernel

private theorem ok_root_3_11_9 : run_root_3_11 T5_9 suffix12739 = some suffix12739 := by decide +kernel

private theorem ok_root_3_11_10 : run_root_3_11 T5_10 suffix12739 = some suffix12739 := by decide +kernel

private theorem ok_root_3_11_11 : run_root_3_11 T5_11 suffix12739 = some suffix12739 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix12086 = some suffix12739 := by
  have h12 : allH [] run_root_3_11 suffix12739 = some suffix12739 := rfl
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

private theorem ok_root_3 : run_root T3_3 suffix9877 = some suffix12739 := by
  have h12 : allH [] run_root_3 suffix12739 = some suffix12739 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix12739 = some suffix12751 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix12751 = some suffix12753 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix12753 = some suffix12766 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix12766 = some suffix12803 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix12803 = some suffix12818 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix12818 = some suffix12825 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix12825 = some suffix12836 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12836 = some suffix12849 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_3.v) T1_2 T2_3 L3 L4 L5 suffix0 = some suffix12849 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_3 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_03

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_2_3 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_3 L3 L4 L5 hs_2_3 = true := by
  rw [Replay02_03.original]
  exact Replay02_03.checked
#print axioms sub2_2_3
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_2_3 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
