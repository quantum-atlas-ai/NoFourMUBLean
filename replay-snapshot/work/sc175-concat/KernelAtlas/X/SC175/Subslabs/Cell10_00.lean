import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell10_00
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_0.v).add v.v) T1_10 T2_0 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix5 = some suffix16 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_0.v).add T3_2.v).add v.v) T1_10 T2_0 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix16 = some suffix16 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix16 = some suffix16 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix16 = some suffix16 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix16 = some suffix16 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix16 = some suffix16 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix16 = some suffix16 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix16 = some suffix24 := by decide +kernel

private noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_2.v).add T4_7.v).add v.v) T1_10 T2_0 T3_2 T4_7 v

private theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix24 = some suffix24 := by decide +kernel

private theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix24 = some suffix28 := by decide +kernel

private theorem ok_root_2_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_2.l T4_7.l T5_2.l suffix29 = some suffix30 := by decide +kernel

private theorem ok_root_2_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_2.l T4_7.l T5_2.r suffix30 = some suffix31 := by decide +kernel

private theorem ok_root_2_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_2.l T4_7.r T5_2.l suffix31 = some suffix31 := by decide +kernel

private theorem ok_root_2_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_2.l T4_7.r T5_2.r suffix31 = some suffix32 := by decide +kernel

private theorem ok_root_2_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_2.r T4_7.l T5_2.l suffix32 = some suffix33 := by decide +kernel

private theorem ok_root_2_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_2.r T4_7.l T5_2.r suffix33 = some suffix34 := by decide +kernel

private theorem ok_root_2_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_2.r T4_7.r T5_2.l suffix34 = some suffix35 := by decide +kernel

private theorem ok_root_2_7_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_2.r T4_7.r T5_2.r suffix35 = some suffix44 := by decide +kernel

private theorem ok_root_2_7_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_2.l T4_7.l T5_2.l suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_7_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_2.l T4_7.l T5_2.r suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_7_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_2.l T4_7.r T5_2.l suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_7_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_2.l T4_7.r T5_2.r suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_7_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_2.r T4_7.l T5_2.l suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_7_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_2.r T4_7.l T5_2.r suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_7_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_2.r T4_7.r T5_2.l suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_7_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_2.r T4_7.r T5_2.r suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_7_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_2.l T4_7.l T5_2.l suffix44 = some suffix51 := by decide +kernel

private theorem ok_root_2_7_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_2.l T4_7.l T5_2.r suffix51 = some suffix60 := by decide +kernel

private theorem ok_root_2_7_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_2.l T4_7.r T5_2.l suffix60 = some suffix64 := by decide +kernel

private theorem ok_root_2_7_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_2.l T4_7.r T5_2.r suffix64 = some suffix77 := by decide +kernel

private theorem ok_root_2_7_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_2.r T4_7.l T5_2.l suffix77 = some suffix120 := by decide +kernel

private theorem ok_root_2_7_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_2.r T4_7.l T5_2.r suffix120 = some suffix243 := by decide +kernel

private theorem ok_root_2_7_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_2.r T4_7.r T5_2.l suffix243 = some suffix259 := by decide +kernel

private theorem ok_root_2_7_2_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.l suffix260 = some suffix261 := by decide +kernel

private theorem ok_root_2_7_2_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.r suffix261 = some suffix262 := by decide +kernel

private theorem ok_root_2_7_2_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.l suffix262 = some suffix263 := by decide +kernel

private theorem ok_root_2_7_2_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.r suffix263 = some suffix264 := by decide +kernel

private theorem ok_root_2_7_2_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.l suffix264 = some suffix265 := by decide +kernel

private theorem ok_root_2_7_2_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.r suffix265 = some suffix266 := by decide +kernel

private theorem ok_root_2_7_2_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.l suffix266 = some suffix267 := by decide +kernel

private theorem ok_root_2_7_2_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.r suffix267 = some suffix300 := by decide +kernel

private theorem ok_root_2_7_2_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.l suffix300 = some suffix301 := by decide +kernel

private theorem ok_root_2_7_2_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.r suffix301 = some suffix302 := by decide +kernel

private theorem ok_root_2_7_2_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.l suffix302 = some suffix302 := by decide +kernel

private theorem ok_root_2_7_2_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.r suffix302 = some suffix303 := by decide +kernel

private theorem ok_root_2_7_2_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.l suffix303 = some suffix304 := by decide +kernel

private theorem ok_root_2_7_2_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.r suffix304 = some suffix305 := by decide +kernel

private theorem ok_root_2_7_2_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.l suffix305 = some suffix306 := by decide +kernel

private theorem ok_root_2_7_2_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.r suffix306 = some suffix307 := by decide +kernel

private theorem ok_root_2_7_2_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.l suffix307 = some suffix340 := by decide +kernel

private theorem ok_root_2_7_2_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.r suffix340 = some suffix373 := by decide +kernel

private theorem ok_root_2_7_2_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.l suffix373 = some suffix404 := by decide +kernel

private theorem ok_root_2_7_2_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.r suffix404 = some suffix437 := by decide +kernel

private theorem ok_root_2_7_2_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.l suffix437 = some suffix470 := by decide +kernel

private theorem ok_root_2_7_2_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.r suffix470 = some suffix503 := by decide +kernel

private theorem ok_root_2_7_2_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.l suffix503 = some suffix536 := by decide +kernel

private theorem ok_root_2_7_2_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.r suffix536 = some suffix569 := by decide +kernel

private theorem ok_root_2_7_2_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.l suffix569 = some suffix570 := by decide +kernel

private theorem ok_root_2_7_2_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.r suffix570 = some suffix571 := by decide +kernel

private theorem ok_root_2_7_2_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.l suffix571 = some suffix572 := by decide +kernel

private theorem ok_root_2_7_2_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.r suffix572 = some suffix573 := by decide +kernel

private theorem ok_root_2_7_2_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.l suffix573 = some suffix574 := by decide +kernel

private theorem ok_root_2_7_2_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.r suffix574 = some suffix575 := by decide +kernel

private theorem ok_root_2_7_2_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.l suffix575 = some suffix576 := by decide +kernel

private theorem ok_root_2_7_2_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.r suffix576 = some suffix608 := by decide +kernel

private theorem ok_root_2_7_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_2.r T4_7.r T5_2.r suffix259 = some suffix608 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_0.l T3_2.r T4_7.r T5_2.r suffix260 = some suffix608
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix307)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix300)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix261)
            · exact ok_root_2_7_2_b23_b0
            · exact ok_root_2_7_2_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix263)
            · exact ok_root_2_7_2_b23_b2
            · exact ok_root_2_7_2_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix265)
            · exact ok_root_2_7_2_b23_b4
            · exact ok_root_2_7_2_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix267)
            · exact ok_root_2_7_2_b23_b6
            · exact ok_root_2_7_2_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix303)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix301)
            · exact ok_root_2_7_2_b23_b8
            · exact ok_root_2_7_2_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix302)
            · exact ok_root_2_7_2_b23_b10
            · exact ok_root_2_7_2_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix304)
            · exact ok_root_2_7_2_b23_b12
            · exact ok_root_2_7_2_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix306)
            · exact ok_root_2_7_2_b23_b14
            · exact ok_root_2_7_2_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix340)
            · exact ok_root_2_7_2_b23_b16
            · exact ok_root_2_7_2_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
            · exact ok_root_2_7_2_b23_b18
            · exact ok_root_2_7_2_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_7_2_b23_b20
            · exact ok_root_2_7_2_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix536)
            · exact ok_root_2_7_2_b23_b22
            · exact ok_root_2_7_2_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_2_7_2_b23_b24
            · exact ok_root_2_7_2_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
            · exact ok_root_2_7_2_b23_b26
            · exact ok_root_2_7_2_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
            · exact ok_root_2_7_2_b23_b28
            · exact ok_root_2_7_2_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix576)
            · exact ok_root_2_7_2_b23_b30
            · exact ok_root_2_7_2_b23_b31

private theorem ok_root_2_7_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_2.l T4_7.l T5_2.l suffix608 = some suffix608 := by decide +kernel

private theorem ok_root_2_7_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_2.l T4_7.l T5_2.r suffix608 = some suffix608 := by decide +kernel

private theorem ok_root_2_7_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_2.l T4_7.r T5_2.l suffix608 = some suffix608 := by decide +kernel

private theorem ok_root_2_7_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_2.l T4_7.r T5_2.r suffix608 = some suffix608 := by decide +kernel

private theorem ok_root_2_7_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_2.r T4_7.l T5_2.l suffix608 = some suffix609 := by decide +kernel

private theorem ok_root_2_7_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_2.r T4_7.l T5_2.r suffix609 = some suffix610 := by decide +kernel

private theorem ok_root_2_7_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_2.r T4_7.r T5_2.l suffix610 = some suffix611 := by decide +kernel

private theorem ok_root_2_7_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_2.r T4_7.r T5_2.r suffix611 = some suffix612 := by decide +kernel

private theorem ok_root_2_7_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_2.v).add T4_7.v).add T5_2.v) T1_10 T2_0 T3_2 T4_7 T5_2 suffix28 = some suffix612 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_0 T3_2 T4_7 T5_2 suffix29 = some suffix612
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
            · exact ok_root_2_7_2_b0
            · exact ok_root_2_7_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix31)
            · exact ok_root_2_7_2_b2
            · exact ok_root_2_7_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix34)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix33)
            · exact ok_root_2_7_2_b4
            · exact ok_root_2_7_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix35)
            · exact ok_root_2_7_2_b6
            · exact ok_root_2_7_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_7_2_b8
            · exact ok_root_2_7_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_7_2_b10
            · exact ok_root_2_7_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_7_2_b12
            · exact ok_root_2_7_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_7_2_b14
            · exact ok_root_2_7_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix60)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix51)
            · exact ok_root_2_7_2_b16
            · exact ok_root_2_7_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
            · exact ok_root_2_7_2_b18
            · exact ok_root_2_7_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix120)
            · exact ok_root_2_7_2_b20
            · exact ok_root_2_7_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix259)
            · exact ok_root_2_7_2_b22
            · exact ok_root_2_7_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
            · exact ok_root_2_7_2_b24
            · exact ok_root_2_7_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
            · exact ok_root_2_7_2_b26
            · exact ok_root_2_7_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix609)
            · exact ok_root_2_7_2_b28
            · exact ok_root_2_7_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
            · exact ok_root_2_7_2_b30
            · exact ok_root_2_7_2_b31

private theorem ok_root_2_7_3 : run_root_2_7 T5_3 suffix612 = some suffix820 := by decide +kernel

private theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_2_7_10 : run_root_2_7 T5_10 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_2_7_11 : run_root_2_7 T5_11 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix24 = some suffix820 := by
  have h12 : allH [] run_root_2_7 suffix820 = some suffix820 := rfl
  have h11 := prepend (f := run_root_2_7) ok_root_2_7_11 h12
  have h10 := prepend (f := run_root_2_7) ok_root_2_7_10 h11
  have h9 := prepend (f := run_root_2_7) ok_root_2_7_9 h10
  have h8 := prepend (f := run_root_2_7) ok_root_2_7_8 h9
  have h7 := prepend (f := run_root_2_7) ok_root_2_7_7 h8
  have h6 := prepend (f := run_root_2_7) ok_root_2_7_6 h7
  have h5 := prepend (f := run_root_2_7) ok_root_2_7_5 h6
  have h4 := prepend (f := run_root_2_7) ok_root_2_7_4 h5
  have h3 := prepend (f := run_root_2_7) ok_root_2_7_3 h4
  have h2 := prepend (f := run_root_2_7) ok_root_2_7_2 h3
  have h1 := prepend (f := run_root_2_7) ok_root_2_7_1 h2
  have h0 := prepend (f := run_root_2_7) ok_root_2_7_0 h1
  exact h0

private noncomputable def run_root_2_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_2.v).add T4_8.v).add v.v) T1_10 T2_0 T3_2 T4_8 v

private theorem ok_root_2_8_0 : run_root_2_8 T5_0 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_2_8_1 : run_root_2_8 T5_1 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_2_8_2 : run_root_2_8 T5_2 suffix820 = some suffix942 := by decide +kernel

private theorem ok_root_2_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.l T3_2.l T4_8.l T5_3.l suffix943 = some suffix943 := by decide +kernel

private theorem ok_root_2_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.l T3_2.l T4_8.l T5_3.r suffix943 = some suffix943 := by decide +kernel

private theorem ok_root_2_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.l T3_2.l T4_8.r T5_3.l suffix943 = some suffix943 := by decide +kernel

private theorem ok_root_2_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.l T3_2.l T4_8.r T5_3.r suffix943 = some suffix943 := by decide +kernel

private theorem ok_root_2_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.l T3_2.r T4_8.l T5_3.l suffix943 = some suffix949 := by decide +kernel

private theorem ok_root_2_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.l T3_2.r T4_8.l T5_3.r suffix949 = some suffix950 := by decide +kernel

private theorem ok_root_2_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.l T3_2.r T4_8.r T5_3.l suffix950 = some suffix951 := by decide +kernel

private theorem ok_root_2_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.l T3_2.r T4_8.r T5_3.r suffix951 = some suffix951 := by decide +kernel

private theorem ok_root_2_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.r T3_2.l T4_8.l T5_3.l suffix951 = some suffix951 := by decide +kernel

private theorem ok_root_2_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.r T3_2.l T4_8.l T5_3.r suffix951 = some suffix951 := by decide +kernel

private theorem ok_root_2_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.r T3_2.l T4_8.r T5_3.l suffix951 = some suffix951 := by decide +kernel

private theorem ok_root_2_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.r T3_2.l T4_8.r T5_3.r suffix951 = some suffix951 := by decide +kernel

private theorem ok_root_2_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.r T3_2.r T4_8.l T5_3.l suffix951 = some suffix951 := by decide +kernel

private theorem ok_root_2_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.r T3_2.r T4_8.l T5_3.r suffix951 = some suffix951 := by decide +kernel

private theorem ok_root_2_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.r T3_2.r T4_8.r T5_3.l suffix951 = some suffix951 := by decide +kernel

private theorem ok_root_2_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.r T3_2.r T4_8.r T5_3.r suffix951 = some suffix951 := by decide +kernel

private theorem ok_root_2_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.l T3_2.l T4_8.l T5_3.l suffix951 = some suffix955 := by decide +kernel

private theorem ok_root_2_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.l T3_2.l T4_8.l T5_3.r suffix955 = some suffix956 := by decide +kernel

private theorem ok_root_2_8_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.l T3_2.l T4_8.r T5_3.l suffix956 = some suffix956 := by decide +kernel

private theorem ok_root_2_8_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.l T3_2.l T4_8.r T5_3.r suffix956 = some suffix956 := by decide +kernel

private theorem ok_root_2_8_3_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.l suffix957 = some suffix958 := by decide +kernel

private theorem ok_root_2_8_3_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.r suffix958 = some suffix959 := by decide +kernel

private theorem ok_root_2_8_3_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.l suffix959 = some suffix960 := by decide +kernel

private theorem ok_root_2_8_3_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.r suffix960 = some suffix961 := by decide +kernel

private theorem ok_root_2_8_3_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.l suffix961 = some suffix994 := by decide +kernel

private theorem ok_root_2_8_3_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.r suffix994 = some suffix1017 := by decide +kernel

private theorem ok_root_2_8_3_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.l suffix1017 = some suffix1040 := by decide +kernel

private theorem ok_root_2_8_3_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.r suffix1040 = some suffix1060 := by decide +kernel

private theorem ok_root_2_8_3_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.l suffix1060 = some suffix1060 := by decide +kernel

private theorem ok_root_2_8_3_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.r suffix1060 = some suffix1060 := by decide +kernel

private theorem ok_root_2_8_3_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.l suffix1060 = some suffix1060 := by decide +kernel

private theorem ok_root_2_8_3_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.r suffix1060 = some suffix1060 := by decide +kernel

private theorem ok_root_2_8_3_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.l suffix1060 = some suffix1061 := by decide +kernel

private theorem ok_root_2_8_3_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.r suffix1061 = some suffix1062 := by decide +kernel

private theorem ok_root_2_8_3_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.l suffix1062 = some suffix1063 := by decide +kernel

private theorem ok_root_2_8_3_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.r suffix1063 = some suffix1064 := by decide +kernel

private theorem ok_root_2_8_3_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.l suffix1064 = some suffix1095 := by decide +kernel

private theorem ok_root_2_8_3_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.r suffix1095 = some suffix1096 := by decide +kernel

private theorem ok_root_2_8_3_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.l suffix1096 = some suffix1097 := by decide +kernel

private theorem ok_root_2_8_3_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.r suffix1097 = some suffix1098 := by decide +kernel

private theorem ok_root_2_8_3_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.l suffix1098 = some suffix1131 := by decide +kernel

private theorem ok_root_2_8_3_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.r suffix1131 = some suffix1164 := by decide +kernel

private theorem ok_root_2_8_3_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.l suffix1164 = some suffix1197 := by decide +kernel

private theorem ok_root_2_8_3_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.r suffix1197 = some suffix1230 := by decide +kernel

private theorem ok_root_2_8_3_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.l suffix1230 = some suffix1231 := by decide +kernel

private theorem ok_root_2_8_3_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.r suffix1231 = some suffix1232 := by decide +kernel

private theorem ok_root_2_8_3_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.l suffix1232 = some suffix1233 := by decide +kernel

private theorem ok_root_2_8_3_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.r suffix1233 = some suffix1234 := by decide +kernel

private theorem ok_root_2_8_3_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.l suffix1234 = some suffix1235 := by decide +kernel

private theorem ok_root_2_8_3_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.r suffix1235 = some suffix1236 := by decide +kernel

private theorem ok_root_2_8_3_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.l suffix1236 = some suffix1237 := by decide +kernel

private theorem ok_root_2_8_3_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.r suffix1237 = some suffix1238 := by decide +kernel

private theorem ok_root_2_8_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.l T3_2.r T4_8.l T5_3.l suffix956 = some suffix1238 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_0.l T3_2.r T4_8.l T5_3.l suffix957 = some suffix1238
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix958)
            · exact ok_root_2_8_3_b20_b0
            · exact ok_root_2_8_3_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix960)
            · exact ok_root_2_8_3_b20_b2
            · exact ok_root_2_8_3_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_2_8_3_b20_b4
            · exact ok_root_2_8_3_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1040)
            · exact ok_root_2_8_3_b20_b6
            · exact ok_root_2_8_3_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_2_8_3_b20_b8
            · exact ok_root_2_8_3_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_2_8_3_b20_b10
            · exact ok_root_2_8_3_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
            · exact ok_root_2_8_3_b20_b12
            · exact ok_root_2_8_3_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
            · exact ok_root_2_8_3_b20_b14
            · exact ok_root_2_8_3_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1230)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1098)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1095)
            · exact ok_root_2_8_3_b20_b16
            · exact ok_root_2_8_3_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
            · exact ok_root_2_8_3_b20_b18
            · exact ok_root_2_8_3_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
            · exact ok_root_2_8_3_b20_b20
            · exact ok_root_2_8_3_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1197)
            · exact ok_root_2_8_3_b20_b22
            · exact ok_root_2_8_3_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1234)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1231)
            · exact ok_root_2_8_3_b20_b24
            · exact ok_root_2_8_3_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1233)
            · exact ok_root_2_8_3_b20_b26
            · exact ok_root_2_8_3_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1235)
            · exact ok_root_2_8_3_b20_b28
            · exact ok_root_2_8_3_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
            · exact ok_root_2_8_3_b20_b30
            · exact ok_root_2_8_3_b20_b31

private theorem ok_root_2_8_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.l T3_2.r T4_8.l T5_3.r suffix1238 = some suffix1248 := by decide +kernel

private theorem ok_root_2_8_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.l T3_2.r T4_8.r T5_3.l suffix1248 = some suffix1257 := by decide +kernel

private theorem ok_root_2_8_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.l T3_2.r T4_8.r T5_3.r suffix1257 = some suffix1262 := by decide +kernel

private theorem ok_root_2_8_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.r T3_2.l T4_8.l T5_3.l suffix1262 = some suffix1262 := by decide +kernel

private theorem ok_root_2_8_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.r T3_2.l T4_8.l T5_3.r suffix1262 = some suffix1262 := by decide +kernel

private theorem ok_root_2_8_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.r T3_2.l T4_8.r T5_3.l suffix1262 = some suffix1262 := by decide +kernel

private theorem ok_root_2_8_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.r T3_2.l T4_8.r T5_3.r suffix1262 = some suffix1262 := by decide +kernel

private theorem ok_root_2_8_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.r T3_2.r T4_8.l T5_3.l suffix1262 = some suffix1265 := by decide +kernel

private theorem ok_root_2_8_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.r T3_2.r T4_8.l T5_3.r suffix1265 = some suffix1265 := by decide +kernel

private theorem ok_root_2_8_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.r T3_2.r T4_8.r T5_3.l suffix1265 = some suffix1265 := by decide +kernel

private theorem ok_root_2_8_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.r T3_2.r T4_8.r T5_3.r suffix1265 = some suffix1265 := by decide +kernel

private theorem ok_root_2_8_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_2.v).add T4_8.v).add T5_3.v) T1_10 T2_0 T3_2 T4_8 T5_3 suffix942 = some suffix1265 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_0 T3_2 T4_8 T5_3 suffix943 = some suffix1265
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_2_8_3_b0
            · exact ok_root_2_8_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_2_8_3_b2
            · exact ok_root_2_8_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
            · exact ok_root_2_8_3_b4
            · exact ok_root_2_8_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_2_8_3_b6
            · exact ok_root_2_8_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_2_8_3_b8
            · exact ok_root_2_8_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_2_8_3_b10
            · exact ok_root_2_8_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_2_8_3_b12
            · exact ok_root_2_8_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_2_8_3_b14
            · exact ok_root_2_8_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix955)
            · exact ok_root_2_8_3_b16
            · exact ok_root_2_8_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
            · exact ok_root_2_8_3_b18
            · exact ok_root_2_8_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1238)
            · exact ok_root_2_8_3_b20
            · exact ok_root_2_8_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1257)
            · exact ok_root_2_8_3_b22
            · exact ok_root_2_8_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
            · exact ok_root_2_8_3_b24
            · exact ok_root_2_8_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
            · exact ok_root_2_8_3_b26
            · exact ok_root_2_8_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1265)
            · exact ok_root_2_8_3_b28
            · exact ok_root_2_8_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1265)
            · exact ok_root_2_8_3_b30
            · exact ok_root_2_8_3_b31

private theorem ok_root_2_8_4 : run_root_2_8 T5_4 suffix1265 = some suffix1266 := by decide +kernel

private theorem ok_root_2_8_5 : run_root_2_8 T5_5 suffix1266 = some suffix1266 := by decide +kernel

private theorem ok_root_2_8_6 : run_root_2_8 T5_6 suffix1266 = some suffix1266 := by decide +kernel

private theorem ok_root_2_8_7 : run_root_2_8 T5_7 suffix1266 = some suffix1266 := by decide +kernel

private theorem ok_root_2_8_8 : run_root_2_8 T5_8 suffix1266 = some suffix1266 := by decide +kernel

private theorem ok_root_2_8_9 : run_root_2_8 T5_9 suffix1266 = some suffix1266 := by decide +kernel

private theorem ok_root_2_8_10 : run_root_2_8 T5_10 suffix1266 = some suffix1266 := by decide +kernel

private theorem ok_root_2_8_11 : run_root_2_8 T5_11 suffix1266 = some suffix1266 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix820 = some suffix1266 := by
  have h12 : allH [] run_root_2_8 suffix1266 = some suffix1266 := rfl
  have h11 := prepend (f := run_root_2_8) ok_root_2_8_11 h12
  have h10 := prepend (f := run_root_2_8) ok_root_2_8_10 h11
  have h9 := prepend (f := run_root_2_8) ok_root_2_8_9 h10
  have h8 := prepend (f := run_root_2_8) ok_root_2_8_8 h9
  have h7 := prepend (f := run_root_2_8) ok_root_2_8_7 h8
  have h6 := prepend (f := run_root_2_8) ok_root_2_8_6 h7
  have h5 := prepend (f := run_root_2_8) ok_root_2_8_5 h6
  have h4 := prepend (f := run_root_2_8) ok_root_2_8_4 h5
  have h3 := prepend (f := run_root_2_8) ok_root_2_8_3 h4
  have h2 := prepend (f := run_root_2_8) ok_root_2_8_2 h3
  have h1 := prepend (f := run_root_2_8) ok_root_2_8_1 h2
  have h0 := prepend (f := run_root_2_8) ok_root_2_8_0 h1
  exact h0

private theorem ok_root_2_9 : run_root_2 T4_9 suffix1266 = some suffix1268 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1268 = some suffix1268 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1268 = some suffix1268 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix16 = some suffix1268 := by
  have h12 : allH [] run_root_2 suffix1268 = some suffix1268 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_0.v).add T3_3.v).add v.v) T1_10 T2_0 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1268 = some suffix1270 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1270 = some suffix1271 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1271 = some suffix1272 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix1272 = some suffix1272 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix1272 = some suffix1272 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix1272 = some suffix1272 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix1272 = some suffix1275 := by decide +kernel

private noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_3.v).add T4_7.v).add v.v) T1_10 T2_0 T3_3 T4_7 v

private theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix1275 = some suffix1275 := by decide +kernel

private theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix1275 = some suffix1277 := by decide +kernel

private theorem ok_root_3_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.l T4_7.l T5_2.l suffix1278 = some suffix1279 := by decide +kernel

private theorem ok_root_3_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.l T4_7.l T5_2.r suffix1279 = some suffix1280 := by decide +kernel

private theorem ok_root_3_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.l T4_7.r T5_2.l suffix1280 = some suffix1281 := by decide +kernel

private theorem ok_root_3_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.l T4_7.r T5_2.r suffix1281 = some suffix1289 := by decide +kernel

private theorem ok_root_3_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.r T4_7.l T5_2.l suffix1289 = some suffix1289 := by decide +kernel

private theorem ok_root_3_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.r T4_7.l T5_2.r suffix1289 = some suffix1289 := by decide +kernel

private theorem ok_root_3_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.r T4_7.r T5_2.l suffix1289 = some suffix1289 := by decide +kernel

private theorem ok_root_3_7_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.r T4_7.r T5_2.r suffix1289 = some suffix1290 := by decide +kernel

private theorem ok_root_3_7_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.l T4_7.l T5_2.l suffix1290 = some suffix1290 := by decide +kernel

private theorem ok_root_3_7_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.l T4_7.l T5_2.r suffix1290 = some suffix1290 := by decide +kernel

private theorem ok_root_3_7_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.l T4_7.r T5_2.l suffix1290 = some suffix1290 := by decide +kernel

private theorem ok_root_3_7_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.l T4_7.r T5_2.r suffix1290 = some suffix1291 := by decide +kernel

private theorem ok_root_3_7_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.r T4_7.l T5_2.l suffix1291 = some suffix1291 := by decide +kernel

private theorem ok_root_3_7_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.r T4_7.l T5_2.r suffix1291 = some suffix1291 := by decide +kernel

private theorem ok_root_3_7_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.r T4_7.r T5_2.l suffix1291 = some suffix1291 := by decide +kernel

private theorem ok_root_3_7_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.r T4_7.r T5_2.r suffix1291 = some suffix1291 := by decide +kernel

private theorem ok_root_3_7_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.l T4_7.l T5_2.l suffix1291 = some suffix1295 := by decide +kernel

private theorem ok_root_3_7_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.l T4_7.l T5_2.r suffix1295 = some suffix1309 := by decide +kernel

private theorem ok_root_3_7_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.l T4_7.r T5_2.l suffix1309 = some suffix1325 := by decide +kernel

private theorem ok_root_3_7_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.l suffix1326 = some suffix1327 := by decide +kernel

private theorem ok_root_3_7_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.r suffix1327 = some suffix1328 := by decide +kernel

private theorem ok_root_3_7_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.l suffix1328 = some suffix1329 := by decide +kernel

private theorem ok_root_3_7_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.r suffix1329 = some suffix1362 := by decide +kernel

private theorem ok_root_3_7_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.l suffix1362 = some suffix1363 := by decide +kernel

private theorem ok_root_3_7_2_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.r suffix1363 = some suffix1364 := by decide +kernel

private theorem ok_root_3_7_2_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.l suffix1364 = some suffix1365 := by decide +kernel

private theorem ok_root_3_7_2_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.r suffix1365 = some suffix1366 := by decide +kernel

private theorem ok_root_3_7_2_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.l suffix1366 = some suffix1367 := by decide +kernel

private theorem ok_root_3_7_2_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.r suffix1367 = some suffix1368 := by decide +kernel

private theorem ok_root_3_7_2_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.l suffix1368 = some suffix1369 := by decide +kernel

private theorem ok_root_3_7_2_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.r suffix1369 = some suffix1370 := by decide +kernel

private theorem ok_root_3_7_2_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.l suffix1370 = some suffix1371 := by decide +kernel

private theorem ok_root_3_7_2_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.r suffix1371 = some suffix1372 := by decide +kernel

private theorem ok_root_3_7_2_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.l suffix1372 = some suffix1373 := by decide +kernel

private theorem ok_root_3_7_2_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.r suffix1373 = some suffix1374 := by decide +kernel

private theorem ok_root_3_7_2_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.l suffix1374 = some suffix1407 := by decide +kernel

private theorem ok_root_3_7_2_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.r suffix1407 = some suffix1440 := by decide +kernel

private theorem ok_root_3_7_2_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.l suffix1440 = some suffix1473 := by decide +kernel

private theorem ok_root_3_7_2_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.r suffix1473 = some suffix1506 := by decide +kernel

private theorem ok_root_3_7_2_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.l suffix1506 = some suffix1507 := by decide +kernel

private theorem ok_root_3_7_2_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.r suffix1507 = some suffix1508 := by decide +kernel

private theorem ok_root_3_7_2_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.l suffix1508 = some suffix1539 := by decide +kernel

private theorem ok_root_3_7_2_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.r suffix1539 = some suffix1572 := by decide +kernel

private theorem ok_root_3_7_2_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.l suffix1572 = some suffix1597 := by decide +kernel

private theorem ok_root_3_7_2_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.r suffix1597 = some suffix1598 := by decide +kernel

private theorem ok_root_3_7_2_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.l suffix1598 = some suffix1630 := by decide +kernel

private theorem ok_root_3_7_2_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.r suffix1630 = some suffix1663 := by decide +kernel

private theorem ok_root_3_7_2_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.l suffix1663 = some suffix1664 := by decide +kernel

private theorem ok_root_3_7_2_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.r suffix1664 = some suffix1665 := by decide +kernel

private theorem ok_root_3_7_2_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.l suffix1665 = some suffix1666 := by decide +kernel

private theorem ok_root_3_7_2_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.r suffix1666 = some suffix1699 := by decide +kernel

private theorem ok_root_3_7_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.l T4_7.r T5_2.r suffix1325 = some suffix1699 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_0.l T3_3.l T4_7.r T5_2.r suffix1326 = some suffix1699
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1366)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1362)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1327)
            · exact ok_root_3_7_2_b19_b0
            · exact ok_root_3_7_2_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1329)
            · exact ok_root_3_7_2_b19_b2
            · exact ok_root_3_7_2_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1363)
            · exact ok_root_3_7_2_b19_b4
            · exact ok_root_3_7_2_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1365)
            · exact ok_root_3_7_2_b19_b6
            · exact ok_root_3_7_2_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
            · exact ok_root_3_7_2_b19_b8
            · exact ok_root_3_7_2_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_3_7_2_b19_b10
            · exact ok_root_3_7_2_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
            · exact ok_root_3_7_2_b19_b12
            · exact ok_root_3_7_2_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1373)
            · exact ok_root_3_7_2_b19_b14
            · exact ok_root_3_7_2_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1407)
            · exact ok_root_3_7_2_b19_b16
            · exact ok_root_3_7_2_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1473)
            · exact ok_root_3_7_2_b19_b18
            · exact ok_root_3_7_2_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1507)
            · exact ok_root_3_7_2_b19_b20
            · exact ok_root_3_7_2_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1539)
            · exact ok_root_3_7_2_b19_b22
            · exact ok_root_3_7_2_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1663)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
            · exact ok_root_3_7_2_b19_b24
            · exact ok_root_3_7_2_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1630)
            · exact ok_root_3_7_2_b19_b26
            · exact ok_root_3_7_2_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1664)
            · exact ok_root_3_7_2_b19_b28
            · exact ok_root_3_7_2_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
            · exact ok_root_3_7_2_b19_b30
            · exact ok_root_3_7_2_b19_b31

private theorem ok_root_3_7_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.r T4_7.l T5_2.l suffix1699 = some suffix1699 := by decide +kernel

private theorem ok_root_3_7_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.r T4_7.l T5_2.r suffix1699 = some suffix1700 := by decide +kernel

private theorem ok_root_3_7_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.r T4_7.r T5_2.l suffix1700 = some suffix1701 := by decide +kernel

private theorem ok_root_3_7_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.r T4_7.r T5_2.r suffix1701 = some suffix1713 := by decide +kernel

private theorem ok_root_3_7_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.l T4_7.l T5_2.l suffix1713 = some suffix1714 := by decide +kernel

private theorem ok_root_3_7_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.l T4_7.l T5_2.r suffix1714 = some suffix1715 := by decide +kernel

private theorem ok_root_3_7_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.l T4_7.r T5_2.l suffix1715 = some suffix1716 := by decide +kernel

private theorem ok_root_3_7_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.l T4_7.r T5_2.r suffix1716 = some suffix1728 := by decide +kernel

private theorem ok_root_3_7_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.r T4_7.l T5_2.l suffix1728 = some suffix1728 := by decide +kernel

private theorem ok_root_3_7_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.r T4_7.l T5_2.r suffix1728 = some suffix1728 := by decide +kernel

private theorem ok_root_3_7_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.r T4_7.r T5_2.l suffix1728 = some suffix1729 := by decide +kernel

private theorem ok_root_3_7_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.r T4_7.r T5_2.r suffix1729 = some suffix1732 := by decide +kernel

private theorem ok_root_3_7_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_3.v).add T4_7.v).add T5_2.v) T1_10 T2_0 T3_3 T4_7 T5_2 suffix1277 = some suffix1732 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_0 T3_3 T4_7 T5_2 suffix1278 = some suffix1732
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1290)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1279)
            · exact ok_root_3_7_2_b0
            · exact ok_root_3_7_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1281)
            · exact ok_root_3_7_2_b2
            · exact ok_root_3_7_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1289)
            · exact ok_root_3_7_2_b4
            · exact ok_root_3_7_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1289)
            · exact ok_root_3_7_2_b6
            · exact ok_root_3_7_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1290)
            · exact ok_root_3_7_2_b8
            · exact ok_root_3_7_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1290)
            · exact ok_root_3_7_2_b10
            · exact ok_root_3_7_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_3_7_2_b12
            · exact ok_root_3_7_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_3_7_2_b14
            · exact ok_root_3_7_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1713)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1699)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1295)
            · exact ok_root_3_7_2_b16
            · exact ok_root_3_7_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
            · exact ok_root_3_7_2_b18
            · exact ok_root_3_7_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1699)
            · exact ok_root_3_7_2_b20
            · exact ok_root_3_7_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
            · exact ok_root_3_7_2_b22
            · exact ok_root_3_7_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
            · exact ok_root_3_7_2_b24
            · exact ok_root_3_7_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
            · exact ok_root_3_7_2_b26
            · exact ok_root_3_7_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
            · exact ok_root_3_7_2_b28
            · exact ok_root_3_7_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
            · exact ok_root_3_7_2_b30
            · exact ok_root_3_7_2_b31

private theorem ok_root_3_7_3 : run_root_3_7 T5_3 suffix1732 = some suffix1883 := by decide +kernel

private theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix1883 = some suffix1884 := by decide +kernel

private theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix1884 = some suffix1884 := by decide +kernel

private theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix1884 = some suffix1884 := by decide +kernel

private theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix1884 = some suffix1884 := by decide +kernel

private theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix1884 = some suffix1884 := by decide +kernel

private theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix1884 = some suffix1884 := by decide +kernel

private theorem ok_root_3_7_10 : run_root_3_7 T5_10 suffix1884 = some suffix1884 := by decide +kernel

private theorem ok_root_3_7_11 : run_root_3_7 T5_11 suffix1884 = some suffix1884 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix1275 = some suffix1884 := by
  have h12 : allH [] run_root_3_7 suffix1884 = some suffix1884 := rfl
  have h11 := prepend (f := run_root_3_7) ok_root_3_7_11 h12
  have h10 := prepend (f := run_root_3_7) ok_root_3_7_10 h11
  have h9 := prepend (f := run_root_3_7) ok_root_3_7_9 h10
  have h8 := prepend (f := run_root_3_7) ok_root_3_7_8 h9
  have h7 := prepend (f := run_root_3_7) ok_root_3_7_7 h8
  have h6 := prepend (f := run_root_3_7) ok_root_3_7_6 h7
  have h5 := prepend (f := run_root_3_7) ok_root_3_7_5 h6
  have h4 := prepend (f := run_root_3_7) ok_root_3_7_4 h5
  have h3 := prepend (f := run_root_3_7) ok_root_3_7_3 h4
  have h2 := prepend (f := run_root_3_7) ok_root_3_7_2 h3
  have h1 := prepend (f := run_root_3_7) ok_root_3_7_1 h2
  have h0 := prepend (f := run_root_3_7) ok_root_3_7_0 h1
  exact h0

private noncomputable def run_root_3_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_3.v).add T4_8.v).add v.v) T1_10 T2_0 T3_3 T4_8 v

private theorem ok_root_3_8_0 : run_root_3_8 T5_0 suffix1884 = some suffix1884 := by decide +kernel

private theorem ok_root_3_8_1 : run_root_3_8 T5_1 suffix1884 = some suffix1885 := by decide +kernel

private theorem ok_root_3_8_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.l T4_8.l T5_2.l suffix1886 = some suffix1887 := by decide +kernel

private theorem ok_root_3_8_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.l T4_8.l T5_2.r suffix1887 = some suffix1896 := by decide +kernel

private theorem ok_root_3_8_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.l T4_8.r T5_2.l suffix1896 = some suffix1896 := by decide +kernel

private theorem ok_root_3_8_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.l T4_8.r T5_2.r suffix1896 = some suffix1897 := by decide +kernel

private theorem ok_root_3_8_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.r T4_8.l T5_2.l suffix1897 = some suffix1897 := by decide +kernel

private theorem ok_root_3_8_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.r T4_8.l T5_2.r suffix1897 = some suffix1898 := by decide +kernel

private theorem ok_root_3_8_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.r T4_8.r T5_2.l suffix1898 = some suffix1898 := by decide +kernel

private theorem ok_root_3_8_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.r T4_8.r T5_2.r suffix1898 = some suffix1899 := by decide +kernel

private theorem ok_root_3_8_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.l T4_8.l T5_2.l suffix1899 = some suffix1899 := by decide +kernel

private theorem ok_root_3_8_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.l T4_8.l T5_2.r suffix1899 = some suffix1900 := by decide +kernel

private theorem ok_root_3_8_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.l T4_8.r T5_2.l suffix1900 = some suffix1900 := by decide +kernel

private theorem ok_root_3_8_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.l T4_8.r T5_2.r suffix1900 = some suffix1900 := by decide +kernel

private theorem ok_root_3_8_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.r T4_8.l T5_2.l suffix1900 = some suffix1900 := by decide +kernel

private theorem ok_root_3_8_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.r T4_8.l T5_2.r suffix1900 = some suffix1901 := by decide +kernel

private theorem ok_root_3_8_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.r T4_8.r T5_2.l suffix1901 = some suffix1901 := by decide +kernel

private theorem ok_root_3_8_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.r T4_8.r T5_2.r suffix1901 = some suffix1901 := by decide +kernel

private theorem ok_root_3_8_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.l T4_8.l T5_2.l suffix1901 = some suffix1910 := by decide +kernel

private theorem ok_root_3_8_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.l suffix1911 = some suffix1912 := by decide +kernel

private theorem ok_root_3_8_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.r suffix1912 = some suffix1945 := by decide +kernel

private theorem ok_root_3_8_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.l suffix1945 = some suffix1946 := by decide +kernel

private theorem ok_root_3_8_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.r suffix1946 = some suffix1947 := by decide +kernel

private theorem ok_root_3_8_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.l suffix1947 = some suffix1948 := by decide +kernel

private theorem ok_root_3_8_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.r suffix1948 = some suffix1978 := by decide +kernel

private theorem ok_root_3_8_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.l suffix1978 = some suffix1979 := by decide +kernel

private theorem ok_root_3_8_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.r suffix1979 = some suffix1980 := by decide +kernel

private theorem ok_root_3_8_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.l suffix1980 = some suffix1981 := by decide +kernel

private theorem ok_root_3_8_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.r suffix1981 = some suffix1982 := by decide +kernel

private theorem ok_root_3_8_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.l suffix1982 = some suffix1983 := by decide +kernel

private theorem ok_root_3_8_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.r suffix1983 = some suffix1984 := by decide +kernel

private theorem ok_root_3_8_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.l suffix1984 = some suffix1985 := by decide +kernel

private theorem ok_root_3_8_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.r suffix1985 = some suffix1986 := by decide +kernel

private theorem ok_root_3_8_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.l suffix1986 = some suffix1987 := by decide +kernel

private theorem ok_root_3_8_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.r suffix1987 = some suffix1988 := by decide +kernel

private theorem ok_root_3_8_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.l suffix1988 = some suffix2021 := by decide +kernel

private theorem ok_root_3_8_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.r suffix2021 = some suffix2054 := by decide +kernel

private theorem ok_root_3_8_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.l suffix2054 = some suffix2055 := by decide +kernel

private theorem ok_root_3_8_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.r suffix2055 = some suffix2088 := by decide +kernel

private theorem ok_root_3_8_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.l suffix2088 = some suffix2118 := by decide +kernel

private theorem ok_root_3_8_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.r suffix2118 = some suffix2151 := by decide +kernel

private theorem ok_root_3_8_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.l suffix2151 = some suffix2152 := by decide +kernel

private theorem ok_root_3_8_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.r suffix2152 = some suffix2185 := by decide +kernel

private theorem ok_root_3_8_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.l suffix2185 = some suffix2186 := by decide +kernel

private theorem ok_root_3_8_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.r suffix2186 = some suffix2219 := by decide +kernel

private theorem ok_root_3_8_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.l suffix2219 = some suffix2220 := by decide +kernel

private theorem ok_root_3_8_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.r suffix2220 = some suffix2247 := by decide +kernel

private theorem ok_root_3_8_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.l suffix2247 = some suffix2248 := by decide +kernel

private theorem ok_root_3_8_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.r suffix2248 = some suffix2281 := by decide +kernel

private theorem ok_root_3_8_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.l suffix2281 = some suffix2282 := by decide +kernel

private theorem ok_root_3_8_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.r suffix2282 = some suffix2315 := by decide +kernel

private theorem ok_root_3_8_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.l T4_8.l T5_2.r suffix1910 = some suffix2315 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_0.l T3_3.l T4_8.l T5_2.r suffix1911 = some suffix2315
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1988)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1980)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1912)
            · exact ok_root_3_8_2_b17_b0
            · exact ok_root_3_8_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1946)
            · exact ok_root_3_8_2_b17_b2
            · exact ok_root_3_8_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1948)
            · exact ok_root_3_8_2_b17_b4
            · exact ok_root_3_8_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
            · exact ok_root_3_8_2_b17_b6
            · exact ok_root_3_8_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1984)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1981)
            · exact ok_root_3_8_2_b17_b8
            · exact ok_root_3_8_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
            · exact ok_root_3_8_2_b17_b10
            · exact ok_root_3_8_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1985)
            · exact ok_root_3_8_2_b17_b12
            · exact ok_root_3_8_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1987)
            · exact ok_root_3_8_2_b17_b14
            · exact ok_root_3_8_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2088)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2021)
            · exact ok_root_3_8_2_b17_b16
            · exact ok_root_3_8_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
            · exact ok_root_3_8_2_b17_b18
            · exact ok_root_3_8_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
            · exact ok_root_3_8_2_b17_b20
            · exact ok_root_3_8_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2152)
            · exact ok_root_3_8_2_b17_b22
            · exact ok_root_3_8_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2186)
            · exact ok_root_3_8_2_b17_b24
            · exact ok_root_3_8_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
            · exact ok_root_3_8_2_b17_b26
            · exact ok_root_3_8_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2248)
            · exact ok_root_3_8_2_b17_b28
            · exact ok_root_3_8_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2282)
            · exact ok_root_3_8_2_b17_b30
            · exact ok_root_3_8_2_b17_b31

private theorem ok_root_3_8_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.l T4_8.r T5_2.l suffix2315 = some suffix2316 := by decide +kernel

private theorem ok_root_3_8_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.l T4_8.r T5_2.r suffix2316 = some suffix2329 := by decide +kernel

private theorem ok_root_3_8_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.r T4_8.l T5_2.l suffix2329 = some suffix2332 := by decide +kernel

private theorem ok_root_3_8_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.r T4_8.l T5_2.r suffix2332 = some suffix2435 := by decide +kernel

private theorem ok_root_3_8_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.r T4_8.r T5_2.l suffix2435 = some suffix2436 := by decide +kernel

private theorem ok_root_3_8_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.r T4_8.r T5_2.r suffix2436 = some suffix2448 := by decide +kernel

private theorem ok_root_3_8_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.l T4_8.l T5_2.l suffix2448 = some suffix2449 := by decide +kernel

private theorem ok_root_3_8_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.l T4_8.l T5_2.r suffix2449 = some suffix2462 := by decide +kernel

private theorem ok_root_3_8_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.l T4_8.r T5_2.l suffix2462 = some suffix2462 := by decide +kernel

private theorem ok_root_3_8_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.l T4_8.r T5_2.r suffix2462 = some suffix2463 := by decide +kernel

private theorem ok_root_3_8_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.r T4_8.l T5_2.l suffix2463 = some suffix2464 := by decide +kernel

private theorem ok_root_3_8_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.r T4_8.l T5_2.r suffix2464 = some suffix2476 := by decide +kernel

private theorem ok_root_3_8_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.r T4_8.r T5_2.l suffix2476 = some suffix2476 := by decide +kernel

private theorem ok_root_3_8_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.r T4_8.r T5_2.r suffix2476 = some suffix2479 := by decide +kernel

private theorem ok_root_3_8_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_3.v).add T4_8.v).add T5_2.v) T1_10 T2_0 T3_3 T4_8 T5_2 suffix1885 = some suffix2479 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_0 T3_3 T4_8 T5_2 suffix1886 = some suffix2479
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1899)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
            · exact ok_root_3_8_2_b0
            · exact ok_root_3_8_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
            · exact ok_root_3_8_2_b2
            · exact ok_root_3_8_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
            · exact ok_root_3_8_2_b4
            · exact ok_root_3_8_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
            · exact ok_root_3_8_2_b6
            · exact ok_root_3_8_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1899)
            · exact ok_root_3_8_2_b8
            · exact ok_root_3_8_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
            · exact ok_root_3_8_2_b10
            · exact ok_root_3_8_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
            · exact ok_root_3_8_2_b12
            · exact ok_root_3_8_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
            · exact ok_root_3_8_2_b14
            · exact ok_root_3_8_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2448)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1910)
            · exact ok_root_3_8_2_b16
            · exact ok_root_3_8_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2316)
            · exact ok_root_3_8_2_b18
            · exact ok_root_3_8_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2332)
            · exact ok_root_3_8_2_b20
            · exact ok_root_3_8_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2436)
            · exact ok_root_3_8_2_b22
            · exact ok_root_3_8_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2449)
            · exact ok_root_3_8_2_b24
            · exact ok_root_3_8_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
            · exact ok_root_3_8_2_b26
            · exact ok_root_3_8_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
            · exact ok_root_3_8_2_b28
            · exact ok_root_3_8_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
            · exact ok_root_3_8_2_b30
            · exact ok_root_3_8_2_b31

private theorem ok_root_3_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.l T3_3.l T4_8.l T5_3.l suffix2480 = some suffix2493 := by decide +kernel

private theorem ok_root_3_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.l T3_3.l T4_8.l T5_3.r suffix2493 = some suffix2496 := by decide +kernel

private theorem ok_root_3_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.l T3_3.l T4_8.r T5_3.l suffix2496 = some suffix2501 := by decide +kernel

private theorem ok_root_3_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.l T3_3.l T4_8.r T5_3.r suffix2501 = some suffix2503 := by decide +kernel

private theorem ok_root_3_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.l T3_3.r T4_8.l T5_3.l suffix2503 = some suffix2504 := by decide +kernel

private theorem ok_root_3_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.l T3_3.r T4_8.l T5_3.r suffix2504 = some suffix2504 := by decide +kernel

private theorem ok_root_3_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.l T3_3.r T4_8.r T5_3.l suffix2504 = some suffix2507 := by decide +kernel

private theorem ok_root_3_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.l T3_3.r T4_8.r T5_3.r suffix2507 = some suffix2508 := by decide +kernel

private theorem ok_root_3_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.r T3_3.l T4_8.l T5_3.l suffix2508 = some suffix2509 := by decide +kernel

private theorem ok_root_3_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.r T3_3.l T4_8.l T5_3.r suffix2509 = some suffix2509 := by decide +kernel

private theorem ok_root_3_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.r T3_3.l T4_8.r T5_3.l suffix2509 = some suffix2509 := by decide +kernel

private theorem ok_root_3_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.r T3_3.l T4_8.r T5_3.r suffix2509 = some suffix2509 := by decide +kernel

private theorem ok_root_3_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_0.r T3_3.r T4_8.l T5_3.l suffix2509 = some suffix2510 := by decide +kernel

private theorem ok_root_3_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_0.r T3_3.r T4_8.l T5_3.r suffix2510 = some suffix2510 := by decide +kernel

private theorem ok_root_3_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_0.r T3_3.r T4_8.r T5_3.l suffix2510 = some suffix2511 := by decide +kernel

private theorem ok_root_3_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_0.r T3_3.r T4_8.r T5_3.r suffix2511 = some suffix2511 := by decide +kernel

private theorem ok_root_3_8_3_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.l suffix2512 = some suffix2545 := by decide +kernel

private theorem ok_root_3_8_3_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.r suffix2545 = some suffix2576 := by decide +kernel

private theorem ok_root_3_8_3_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.l suffix2576 = some suffix2609 := by decide +kernel

private theorem ok_root_3_8_3_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.r suffix2609 = some suffix2641 := by decide +kernel

private theorem ok_root_3_8_3_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.l suffix2641 = some suffix2674 := by decide +kernel

private theorem ok_root_3_8_3_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.r suffix2674 = some suffix2691 := by decide +kernel

private theorem ok_root_3_8_3_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.l suffix2691 = some suffix2724 := by decide +kernel

private theorem ok_root_3_8_3_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.r suffix2724 = some suffix2755 := by decide +kernel

private theorem ok_root_3_8_3_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.l suffix2755 = some suffix2756 := by decide +kernel

private theorem ok_root_3_8_3_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.r suffix2756 = some suffix2757 := by decide +kernel

private theorem ok_root_3_8_3_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.l suffix2757 = some suffix2758 := by decide +kernel

private theorem ok_root_3_8_3_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.r suffix2758 = some suffix2759 := by decide +kernel

private theorem ok_root_3_8_3_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.l suffix2759 = some suffix2760 := by decide +kernel

private theorem ok_root_3_8_3_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.r suffix2760 = some suffix2761 := by decide +kernel

private theorem ok_root_3_8_3_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.l suffix2761 = some suffix2786 := by decide +kernel

private theorem ok_root_3_8_3_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.r suffix2786 = some suffix2787 := by decide +kernel

private theorem ok_root_3_8_3_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.l suffix2787 = some suffix2820 := by decide +kernel

private theorem ok_root_3_8_3_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.r suffix2820 = some suffix2853 := by decide +kernel

private theorem ok_root_3_8_3_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.l suffix2853 = some suffix2886 := by decide +kernel

private theorem ok_root_3_8_3_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.r suffix2886 = some suffix2919 := by decide +kernel

private theorem ok_root_3_8_3_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.l suffix2919 = some suffix2952 := by decide +kernel

private theorem ok_root_3_8_3_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.r suffix2952 = some suffix2983 := by decide +kernel

private theorem ok_root_3_8_3_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.l suffix2983 = some suffix3016 := by decide +kernel

private theorem ok_root_3_8_3_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.r suffix3016 = some suffix3049 := by decide +kernel

private theorem ok_root_3_8_3_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.l suffix3049 = some suffix3082 := by decide +kernel

private theorem ok_root_3_8_3_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.r suffix3082 = some suffix3114 := by decide +kernel

private theorem ok_root_3_8_3_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.l suffix3114 = some suffix3147 := by decide +kernel

private theorem ok_root_3_8_3_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.r suffix3147 = some suffix3179 := by decide +kernel

private theorem ok_root_3_8_3_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.l suffix3179 = some suffix3212 := by decide +kernel

private theorem ok_root_3_8_3_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.r suffix3212 = some suffix3244 := by decide +kernel

private theorem ok_root_3_8_3_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.l suffix3244 = some suffix3277 := by decide +kernel

private theorem ok_root_3_8_3_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.r suffix3277 = some suffix3310 := by decide +kernel

private theorem ok_root_3_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.l T3_3.l T4_8.l T5_3.l suffix2511 = some suffix3310 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_0.l T3_3.l T4_8.l T5_3.l suffix2512 = some suffix3310
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2787)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2545)
            · exact ok_root_3_8_3_b16_b0
            · exact ok_root_3_8_3_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2609)
            · exact ok_root_3_8_3_b16_b2
            · exact ok_root_3_8_3_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2674)
            · exact ok_root_3_8_3_b16_b4
            · exact ok_root_3_8_3_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
            · exact ok_root_3_8_3_b16_b6
            · exact ok_root_3_8_3_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
            · exact ok_root_3_8_3_b16_b8
            · exact ok_root_3_8_3_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2758)
            · exact ok_root_3_8_3_b16_b10
            · exact ok_root_3_8_3_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2760)
            · exact ok_root_3_8_3_b16_b12
            · exact ok_root_3_8_3_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2786)
            · exact ok_root_3_8_3_b16_b14
            · exact ok_root_3_8_3_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3049)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
            · exact ok_root_3_8_3_b16_b16
            · exact ok_root_3_8_3_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2886)
            · exact ok_root_3_8_3_b16_b18
            · exact ok_root_3_8_3_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2952)
            · exact ok_root_3_8_3_b16_b20
            · exact ok_root_3_8_3_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
            · exact ok_root_3_8_3_b16_b22
            · exact ok_root_3_8_3_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
            · exact ok_root_3_8_3_b16_b24
            · exact ok_root_3_8_3_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
            · exact ok_root_3_8_3_b16_b26
            · exact ok_root_3_8_3_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3212)
            · exact ok_root_3_8_3_b16_b28
            · exact ok_root_3_8_3_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
            · exact ok_root_3_8_3_b16_b30
            · exact ok_root_3_8_3_b16_b31

private theorem ok_root_3_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.l T3_3.l T4_8.l T5_3.r suffix3310 = some suffix3385 := by decide +kernel

private theorem ok_root_3_8_3_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.l suffix3386 = some suffix3387 := by decide +kernel

private theorem ok_root_3_8_3_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.r suffix3387 = some suffix3407 := by decide +kernel

private theorem ok_root_3_8_3_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.l suffix3407 = some suffix3407 := by decide +kernel

private theorem ok_root_3_8_3_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.r suffix3407 = some suffix3408 := by decide +kernel

private theorem ok_root_3_8_3_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.l suffix3408 = some suffix3433 := by decide +kernel

private theorem ok_root_3_8_3_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.r suffix3433 = some suffix3460 := by decide +kernel

private theorem ok_root_3_8_3_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.l suffix3460 = some suffix3461 := by decide +kernel

private theorem ok_root_3_8_3_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.r suffix3461 = some suffix3462 := by decide +kernel

private theorem ok_root_3_8_3_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.l suffix3462 = some suffix3463 := by decide +kernel

private theorem ok_root_3_8_3_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.r suffix3463 = some suffix3464 := by decide +kernel

private theorem ok_root_3_8_3_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.l suffix3464 = some suffix3464 := by decide +kernel

private theorem ok_root_3_8_3_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.r suffix3464 = some suffix3464 := by decide +kernel

private theorem ok_root_3_8_3_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.l suffix3464 = some suffix3465 := by decide +kernel

private theorem ok_root_3_8_3_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.r suffix3465 = some suffix3466 := by decide +kernel

private theorem ok_root_3_8_3_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.l suffix3466 = some suffix3467 := by decide +kernel

private theorem ok_root_3_8_3_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.r suffix3467 = some suffix3468 := by decide +kernel

private theorem ok_root_3_8_3_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.l suffix3468 = some suffix3500 := by decide +kernel

private theorem ok_root_3_8_3_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.r suffix3500 = some suffix3533 := by decide +kernel

private theorem ok_root_3_8_3_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.l suffix3533 = some suffix3534 := by decide +kernel

private theorem ok_root_3_8_3_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.r suffix3534 = some suffix3535 := by decide +kernel

private theorem ok_root_3_8_3_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.l suffix3535 = some suffix3568 := by decide +kernel

private theorem ok_root_3_8_3_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.r suffix3568 = some suffix3601 := by decide +kernel

private theorem ok_root_3_8_3_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.l suffix3601 = some suffix3602 := by decide +kernel

private theorem ok_root_3_8_3_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.r suffix3602 = some suffix3603 := by decide +kernel

private theorem ok_root_3_8_3_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.l suffix3603 = some suffix3604 := by decide +kernel

private theorem ok_root_3_8_3_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.r suffix3604 = some suffix3605 := by decide +kernel

private theorem ok_root_3_8_3_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.l suffix3605 = some suffix3606 := by decide +kernel

private theorem ok_root_3_8_3_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.r suffix3606 = some suffix3607 := by decide +kernel

private theorem ok_root_3_8_3_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.l suffix3607 = some suffix3639 := by decide +kernel

private theorem ok_root_3_8_3_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.r suffix3639 = some suffix3672 := by decide +kernel

private theorem ok_root_3_8_3_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.l suffix3672 = some suffix3673 := by decide +kernel

private theorem ok_root_3_8_3_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.r suffix3673 = some suffix3674 := by decide +kernel

private theorem ok_root_3_8_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.l T3_3.l T4_8.r T5_3.l suffix3385 = some suffix3674 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_0.l T3_3.l T4_8.r T5_3.l suffix3386 = some suffix3674
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3468)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3462)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3387)
            · exact ok_root_3_8_3_b18_b0
            · exact ok_root_3_8_3_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
            · exact ok_root_3_8_3_b18_b2
            · exact ok_root_3_8_3_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3433)
            · exact ok_root_3_8_3_b18_b4
            · exact ok_root_3_8_3_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3461)
            · exact ok_root_3_8_3_b18_b6
            · exact ok_root_3_8_3_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3463)
            · exact ok_root_3_8_3_b18_b8
            · exact ok_root_3_8_3_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3464)
            · exact ok_root_3_8_3_b18_b10
            · exact ok_root_3_8_3_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3465)
            · exact ok_root_3_8_3_b18_b12
            · exact ok_root_3_8_3_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3467)
            · exact ok_root_3_8_3_b18_b14
            · exact ok_root_3_8_3_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3535)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3500)
            · exact ok_root_3_8_3_b18_b16
            · exact ok_root_3_8_3_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3534)
            · exact ok_root_3_8_3_b18_b18
            · exact ok_root_3_8_3_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3568)
            · exact ok_root_3_8_3_b18_b20
            · exact ok_root_3_8_3_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
            · exact ok_root_3_8_3_b18_b22
            · exact ok_root_3_8_3_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3604)
            · exact ok_root_3_8_3_b18_b24
            · exact ok_root_3_8_3_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3606)
            · exact ok_root_3_8_3_b18_b26
            · exact ok_root_3_8_3_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3639)
            · exact ok_root_3_8_3_b18_b28
            · exact ok_root_3_8_3_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
            · exact ok_root_3_8_3_b18_b30
            · exact ok_root_3_8_3_b18_b31

private theorem ok_root_3_8_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.l T3_3.l T4_8.r T5_3.r suffix3674 = some suffix3756 := by decide +kernel

private theorem ok_root_3_8_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.l T3_3.r T4_8.l T5_3.l suffix3756 = some suffix4010 := by decide +kernel

private theorem ok_root_3_8_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.l T3_3.r T4_8.l T5_3.r suffix4010 = some suffix4027 := by decide +kernel

private theorem ok_root_3_8_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.l T3_3.r T4_8.r T5_3.l suffix4027 = some suffix4228 := by decide +kernel

private theorem ok_root_3_8_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.l T3_3.r T4_8.r T5_3.r suffix4228 = some suffix4319 := by decide +kernel

private theorem ok_root_3_8_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.r T3_3.l T4_8.l T5_3.l suffix4319 = some suffix4336 := by decide +kernel

private theorem ok_root_3_8_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.r T3_3.l T4_8.l T5_3.r suffix4336 = some suffix4337 := by decide +kernel

private theorem ok_root_3_8_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.r T3_3.l T4_8.r T5_3.l suffix4337 = some suffix4346 := by decide +kernel

private theorem ok_root_3_8_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.r T3_3.l T4_8.r T5_3.r suffix4346 = some suffix4349 := by decide +kernel

private theorem ok_root_3_8_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_0.r T3_3.r T4_8.l T5_3.l suffix4349 = some suffix4413 := by decide +kernel

private theorem ok_root_3_8_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_0.r T3_3.r T4_8.l T5_3.r suffix4413 = some suffix4417 := by decide +kernel

private theorem ok_root_3_8_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_0.r T3_3.r T4_8.r T5_3.l suffix4417 = some suffix4490 := by decide +kernel

private theorem ok_root_3_8_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_0.r T3_3.r T4_8.r T5_3.r suffix4490 = some suffix4497 := by decide +kernel

private theorem ok_root_3_8_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_3.v).add T4_8.v).add T5_3.v) T1_10 T2_0 T3_3 T4_8 T5_3 suffix2479 = some suffix4497 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_0 T3_3 T4_8 T5_3 suffix2480 = some suffix4497
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
            · exact ok_root_3_8_3_b0
            · exact ok_root_3_8_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2501)
            · exact ok_root_3_8_3_b2
            · exact ok_root_3_8_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
            · exact ok_root_3_8_3_b4
            · exact ok_root_3_8_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
            · exact ok_root_3_8_3_b6
            · exact ok_root_3_8_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
            · exact ok_root_3_8_3_b8
            · exact ok_root_3_8_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
            · exact ok_root_3_8_3_b10
            · exact ok_root_3_8_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_3_8_3_b12
            · exact ok_root_3_8_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
            · exact ok_root_3_8_3_b14
            · exact ok_root_3_8_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4319)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3756)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
            · exact ok_root_3_8_3_b16
            · exact ok_root_3_8_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3674)
            · exact ok_root_3_8_3_b18
            · exact ok_root_3_8_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
            · exact ok_root_3_8_3_b20
            · exact ok_root_3_8_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4228)
            · exact ok_root_3_8_3_b22
            · exact ok_root_3_8_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4336)
            · exact ok_root_3_8_3_b24
            · exact ok_root_3_8_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4346)
            · exact ok_root_3_8_3_b26
            · exact ok_root_3_8_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4413)
            · exact ok_root_3_8_3_b28
            · exact ok_root_3_8_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4490)
            · exact ok_root_3_8_3_b30
            · exact ok_root_3_8_3_b31

private theorem ok_root_3_8_4 : run_root_3_8 T5_4 suffix4497 = some suffix4502 := by decide +kernel

private theorem ok_root_3_8_5 : run_root_3_8 T5_5 suffix4502 = some suffix4502 := by decide +kernel

private theorem ok_root_3_8_6 : run_root_3_8 T5_6 suffix4502 = some suffix4502 := by decide +kernel

private theorem ok_root_3_8_7 : run_root_3_8 T5_7 suffix4502 = some suffix4502 := by decide +kernel

private theorem ok_root_3_8_8 : run_root_3_8 T5_8 suffix4502 = some suffix4502 := by decide +kernel

private theorem ok_root_3_8_9 : run_root_3_8 T5_9 suffix4502 = some suffix4502 := by decide +kernel

private theorem ok_root_3_8_10 : run_root_3_8 T5_10 suffix4502 = some suffix4502 := by decide +kernel

private theorem ok_root_3_8_11 : run_root_3_8 T5_11 suffix4502 = some suffix4502 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix1884 = some suffix4502 := by
  have h12 : allH [] run_root_3_8 suffix4502 = some suffix4502 := rfl
  have h11 := prepend (f := run_root_3_8) ok_root_3_8_11 h12
  have h10 := prepend (f := run_root_3_8) ok_root_3_8_10 h11
  have h9 := prepend (f := run_root_3_8) ok_root_3_8_9 h10
  have h8 := prepend (f := run_root_3_8) ok_root_3_8_8 h9
  have h7 := prepend (f := run_root_3_8) ok_root_3_8_7 h8
  have h6 := prepend (f := run_root_3_8) ok_root_3_8_6 h7
  have h5 := prepend (f := run_root_3_8) ok_root_3_8_5 h6
  have h4 := prepend (f := run_root_3_8) ok_root_3_8_4 h5
  have h3 := prepend (f := run_root_3_8) ok_root_3_8_3 h4
  have h2 := prepend (f := run_root_3_8) ok_root_3_8_2 h3
  have h1 := prepend (f := run_root_3_8) ok_root_3_8_1 h2
  have h0 := prepend (f := run_root_3_8) ok_root_3_8_0 h1
  exact h0

private theorem ok_root_3_9 : run_root_3 T4_9 suffix4502 = some suffix4530 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix4530 = some suffix4532 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix4532 = some suffix4535 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1268 = some suffix4535 := by
  have h12 : allH [] run_root_3 suffix4535 = some suffix4535 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix4535 = some suffix4590 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix4590 = some suffix4612 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4612 = some suffix4631 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4631 = some suffix4732 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4732 = some suffix4761 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4761 = some suffix4808 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4808 = some suffix4979 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4979 = some suffix5003 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_0.v) T1_10 T2_0 L3 L4 L5 suffix0 = some suffix5003 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_0 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_00

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_10_0 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_0 L3 L4 L5 hs_10_0 = true := by
  rw [Replay10_00.original]
  exact Replay10_00.checked
#print axioms sub2_10_0
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_10_0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
