import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell10_08
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_8.v).add v.v) T1_10 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix11 = some suffix32 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_8.v).add T3_2.v).add v.v) T1_10 T2_8 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix32 = some suffix32 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix32 = some suffix34 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix34 = some suffix34 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix34 = some suffix34 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix34 = some suffix34 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix34 = some suffix36 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix36 = some suffix46 := by decide +kernel

private noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_2.v).add T4_7.v).add v.v) T1_10 T2_8 T3_2 T4_7 v

private theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix46 = some suffix47 := by decide +kernel

private theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_2_7_2 : run_root_2_7 T5_2 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_2_7_3 : run_root_2_7 T5_3 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix47 = some suffix47 := by decide +kernel

private theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix47 = some suffix51 := by decide +kernel

private theorem ok_root_2_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_2.l T4_7.l T5_10.l suffix52 = some suffix53 := by decide +kernel

private theorem ok_root_2_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_2.l T4_7.l T5_10.r suffix53 = some suffix54 := by decide +kernel

private theorem ok_root_2_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_2.l T4_7.r T5_10.l suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_2_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_2.l T4_7.r T5_10.r suffix54 = some suffix55 := by decide +kernel

private theorem ok_root_2_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_2.r T4_7.l T5_10.l suffix55 = some suffix56 := by decide +kernel

private theorem ok_root_2_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_2.r T4_7.l T5_10.r suffix56 = some suffix57 := by decide +kernel

private theorem ok_root_2_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_2.r T4_7.r T5_10.l suffix57 = some suffix58 := by decide +kernel

private theorem ok_root_2_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_2.r T4_7.r T5_10.r suffix58 = some suffix59 := by decide +kernel

private theorem ok_root_2_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_2.l T4_7.l T5_10.l suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_2_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_2.l T4_7.l T5_10.r suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_2_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_2.l T4_7.r T5_10.l suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_2_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_2.l T4_7.r T5_10.r suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_2_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_2.r T4_7.l T5_10.l suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_2_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_2.r T4_7.l T5_10.r suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_2_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_2.r T4_7.r T5_10.l suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_2_7_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_2.r T4_7.r T5_10.r suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_2_7_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_2.l T4_7.l T5_10.l suffix59 = some suffix67 := by decide +kernel

private theorem ok_root_2_7_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.l T3_2.l T4_7.l T5_10.r suffix67 = some suffix80 := by decide +kernel

private theorem ok_root_2_7_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.l T3_2.l T4_7.r T5_10.l suffix80 = some suffix83 := by decide +kernel

private theorem ok_root_2_7_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.l T3_2.l T4_7.r T5_10.r suffix83 = some suffix96 := by decide +kernel

private theorem ok_root_2_7_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_2.r T4_7.l T5_10.l suffix96 = some suffix113 := by decide +kernel

private theorem ok_root_2_7_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.l T3_2.r T4_7.l T5_10.r suffix113 = some suffix228 := by decide +kernel

private theorem ok_root_2_7_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.l T3_2.r T4_7.r T5_10.l suffix228 = some suffix244 := by decide +kernel

private theorem ok_root_2_7_10_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.l suffix245 = some suffix246 := by decide +kernel

private theorem ok_root_2_7_10_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.r suffix246 = some suffix247 := by decide +kernel

private theorem ok_root_2_7_10_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.l suffix247 = some suffix248 := by decide +kernel

private theorem ok_root_2_7_10_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.r suffix248 = some suffix249 := by decide +kernel

private theorem ok_root_2_7_10_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.l suffix249 = some suffix250 := by decide +kernel

private theorem ok_root_2_7_10_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.r suffix250 = some suffix251 := by decide +kernel

private theorem ok_root_2_7_10_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.l suffix251 = some suffix252 := by decide +kernel

private theorem ok_root_2_7_10_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.r suffix252 = some suffix253 := by decide +kernel

private theorem ok_root_2_7_10_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.l suffix253 = some suffix254 := by decide +kernel

private theorem ok_root_2_7_10_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.r suffix254 = some suffix255 := by decide +kernel

private theorem ok_root_2_7_10_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.l suffix255 = some suffix255 := by decide +kernel

private theorem ok_root_2_7_10_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.r suffix255 = some suffix256 := by decide +kernel

private theorem ok_root_2_7_10_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.l suffix256 = some suffix257 := by decide +kernel

private theorem ok_root_2_7_10_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.r suffix257 = some suffix258 := by decide +kernel

private theorem ok_root_2_7_10_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.l suffix258 = some suffix259 := by decide +kernel

private theorem ok_root_2_7_10_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.r suffix259 = some suffix260 := by decide +kernel

private theorem ok_root_2_7_10_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.l suffix260 = some suffix293 := by decide +kernel

private theorem ok_root_2_7_10_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.r suffix293 = some suffix326 := by decide +kernel

private theorem ok_root_2_7_10_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.l suffix326 = some suffix357 := by decide +kernel

private theorem ok_root_2_7_10_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.r suffix357 = some suffix390 := by decide +kernel

private theorem ok_root_2_7_10_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.l suffix390 = some suffix423 := by decide +kernel

private theorem ok_root_2_7_10_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.r suffix423 = some suffix456 := by decide +kernel

private theorem ok_root_2_7_10_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.l suffix456 = some suffix489 := by decide +kernel

private theorem ok_root_2_7_10_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.r suffix489 = some suffix522 := by decide +kernel

private theorem ok_root_2_7_10_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.l suffix522 = some suffix523 := by decide +kernel

private theorem ok_root_2_7_10_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.r suffix523 = some suffix524 := by decide +kernel

private theorem ok_root_2_7_10_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.l suffix524 = some suffix525 := by decide +kernel

private theorem ok_root_2_7_10_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.r suffix525 = some suffix526 := by decide +kernel

private theorem ok_root_2_7_10_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.l suffix526 = some suffix527 := by decide +kernel

private theorem ok_root_2_7_10_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.r suffix527 = some suffix556 := by decide +kernel

private theorem ok_root_2_7_10_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.l suffix556 = some suffix557 := by decide +kernel

private theorem ok_root_2_7_10_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.r suffix557 = some suffix590 := by decide +kernel

private theorem ok_root_2_7_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.l T3_2.r T4_7.r T5_10.r suffix244 = some suffix590 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_8.l T3_2.r T4_7.r T5_10.r suffix245 = some suffix590
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix260)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix246)
            · exact ok_root_2_7_10_b23_b0
            · exact ok_root_2_7_10_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix248)
            · exact ok_root_2_7_10_b23_b2
            · exact ok_root_2_7_10_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix250)
            · exact ok_root_2_7_10_b23_b4
            · exact ok_root_2_7_10_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix252)
            · exact ok_root_2_7_10_b23_b6
            · exact ok_root_2_7_10_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix254)
            · exact ok_root_2_7_10_b23_b8
            · exact ok_root_2_7_10_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix255)
            · exact ok_root_2_7_10_b23_b10
            · exact ok_root_2_7_10_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix257)
            · exact ok_root_2_7_10_b23_b12
            · exact ok_root_2_7_10_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix259)
            · exact ok_root_2_7_10_b23_b14
            · exact ok_root_2_7_10_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix293)
            · exact ok_root_2_7_10_b23_b16
            · exact ok_root_2_7_10_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix357)
            · exact ok_root_2_7_10_b23_b18
            · exact ok_root_2_7_10_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
            · exact ok_root_2_7_10_b23_b20
            · exact ok_root_2_7_10_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix489)
            · exact ok_root_2_7_10_b23_b22
            · exact ok_root_2_7_10_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix526)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix523)
            · exact ok_root_2_7_10_b23_b24
            · exact ok_root_2_7_10_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix525)
            · exact ok_root_2_7_10_b23_b26
            · exact ok_root_2_7_10_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix527)
            · exact ok_root_2_7_10_b23_b28
            · exact ok_root_2_7_10_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix557)
            · exact ok_root_2_7_10_b23_b30
            · exact ok_root_2_7_10_b23_b31

private theorem ok_root_2_7_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.r T3_2.l T4_7.l T5_10.l suffix590 = some suffix590 := by decide +kernel

private theorem ok_root_2_7_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.r T3_2.l T4_7.l T5_10.r suffix590 = some suffix591 := by decide +kernel

private theorem ok_root_2_7_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.r T3_2.l T4_7.r T5_10.l suffix591 = some suffix591 := by decide +kernel

private theorem ok_root_2_7_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.r T3_2.l T4_7.r T5_10.r suffix591 = some suffix591 := by decide +kernel

private theorem ok_root_2_7_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.r T3_2.r T4_7.l T5_10.l suffix591 = some suffix592 := by decide +kernel

private theorem ok_root_2_7_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.r T3_2.r T4_7.l T5_10.r suffix592 = some suffix593 := by decide +kernel

private theorem ok_root_2_7_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.r T3_2.r T4_7.r T5_10.l suffix593 = some suffix594 := by decide +kernel

private theorem ok_root_2_7_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.r T3_2.r T4_7.r T5_10.r suffix594 = some suffix599 := by decide +kernel

private theorem ok_root_2_7_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_2.v).add T4_7.v).add T5_10.v) T1_10 T2_8 T3_2 T4_7 T5_10 suffix51 = some suffix599 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_8 T3_2 T4_7 T5_10 suffix52 = some suffix599
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix55)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix54)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix53)
            · exact ok_root_2_7_10_b0
            · exact ok_root_2_7_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix54)
            · exact ok_root_2_7_10_b2
            · exact ok_root_2_7_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix57)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
            · exact ok_root_2_7_10_b4
            · exact ok_root_2_7_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix58)
            · exact ok_root_2_7_10_b6
            · exact ok_root_2_7_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
            · exact ok_root_2_7_10_b8
            · exact ok_root_2_7_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
            · exact ok_root_2_7_10_b10
            · exact ok_root_2_7_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
            · exact ok_root_2_7_10_b12
            · exact ok_root_2_7_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
            · exact ok_root_2_7_10_b14
            · exact ok_root_2_7_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix96)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix80)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix67)
            · exact ok_root_2_7_10_b16
            · exact ok_root_2_7_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix83)
            · exact ok_root_2_7_10_b18
            · exact ok_root_2_7_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix113)
            · exact ok_root_2_7_10_b20
            · exact ok_root_2_7_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix244)
            · exact ok_root_2_7_10_b22
            · exact ok_root_2_7_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
            · exact ok_root_2_7_10_b24
            · exact ok_root_2_7_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_7_10_b26
            · exact ok_root_2_7_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
            · exact ok_root_2_7_10_b28
            · exact ok_root_2_7_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
            · exact ok_root_2_7_10_b30
            · exact ok_root_2_7_10_b31

private theorem ok_root_2_7_11 : run_root_2_7 T5_11 suffix599 = some suffix750 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix46 = some suffix750 := by
  have h12 : allH [] run_root_2_7 suffix750 = some suffix750 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_2.v).add T4_8.v).add v.v) T1_10 T2_8 T3_2 T4_8 v

private theorem ok_root_2_8_0 : run_root_2_8 T5_0 suffix750 = some suffix752 := by decide +kernel

private theorem ok_root_2_8_1 : run_root_2_8 T5_1 suffix752 = some suffix752 := by decide +kernel

private theorem ok_root_2_8_2 : run_root_2_8 T5_2 suffix752 = some suffix752 := by decide +kernel

private theorem ok_root_2_8_3 : run_root_2_8 T5_3 suffix752 = some suffix752 := by decide +kernel

private theorem ok_root_2_8_4 : run_root_2_8 T5_4 suffix752 = some suffix752 := by decide +kernel

private theorem ok_root_2_8_5 : run_root_2_8 T5_5 suffix752 = some suffix752 := by decide +kernel

private theorem ok_root_2_8_6 : run_root_2_8 T5_6 suffix752 = some suffix752 := by decide +kernel

private theorem ok_root_2_8_7 : run_root_2_8 T5_7 suffix752 = some suffix752 := by decide +kernel

private theorem ok_root_2_8_8 : run_root_2_8 T5_8 suffix752 = some suffix752 := by decide +kernel

private theorem ok_root_2_8_9 : run_root_2_8 T5_9 suffix752 = some suffix752 := by decide +kernel

private theorem ok_root_2_8_10 : run_root_2_8 T5_10 suffix752 = some suffix870 := by decide +kernel

private theorem ok_root_2_8_11 : run_root_2_8 T5_11 suffix870 = some suffix1054 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix750 = some suffix1054 := by
  have h12 : allH [] run_root_2_8 suffix1054 = some suffix1054 := rfl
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

private theorem ok_root_2_9 : run_root_2 T4_9 suffix1054 = some suffix1056 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1056 = some suffix1056 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1056 = some suffix1056 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix32 = some suffix1056 := by
  have h12 : allH [] run_root_2 suffix1056 = some suffix1056 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_8.v).add T3_3.v).add v.v) T1_10 T2_8 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1056 = some suffix1056 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1056 = some suffix1056 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1056 = some suffix1056 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix1056 = some suffix1056 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix1056 = some suffix1056 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix1056 = some suffix1056 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix1056 = some suffix1058 := by decide +kernel

private noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_3.v).add T4_7.v).add v.v) T1_10 T2_8 T3_3 T4_7 v

private theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix1058 = some suffix1059 := by decide +kernel

private theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix1059 = some suffix1059 := by decide +kernel

private theorem ok_root_3_7_2 : run_root_3_7 T5_2 suffix1059 = some suffix1059 := by decide +kernel

private theorem ok_root_3_7_3 : run_root_3_7 T5_3 suffix1059 = some suffix1059 := by decide +kernel

private theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix1059 = some suffix1059 := by decide +kernel

private theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix1059 = some suffix1059 := by decide +kernel

private theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix1059 = some suffix1060 := by decide +kernel

private theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix1060 = some suffix1061 := by decide +kernel

private theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix1061 = some suffix1062 := by decide +kernel

private theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix1062 = some suffix1065 := by decide +kernel

private theorem ok_root_3_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.l T4_7.l T5_10.l suffix1066 = some suffix1066 := by decide +kernel

private theorem ok_root_3_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.l T4_7.l T5_10.r suffix1066 = some suffix1066 := by decide +kernel

private theorem ok_root_3_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.l T4_7.r T5_10.l suffix1066 = some suffix1067 := by decide +kernel

private theorem ok_root_3_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.l T4_7.r T5_10.r suffix1067 = some suffix1068 := by decide +kernel

private theorem ok_root_3_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.r T4_7.l T5_10.l suffix1068 = some suffix1068 := by decide +kernel

private theorem ok_root_3_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.r T4_7.l T5_10.r suffix1068 = some suffix1068 := by decide +kernel

private theorem ok_root_3_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.r T4_7.r T5_10.l suffix1068 = some suffix1068 := by decide +kernel

private theorem ok_root_3_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.r T4_7.r T5_10.r suffix1068 = some suffix1069 := by decide +kernel

private theorem ok_root_3_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.l T4_7.l T5_10.l suffix1069 = some suffix1069 := by decide +kernel

private theorem ok_root_3_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.l T4_7.l T5_10.r suffix1069 = some suffix1069 := by decide +kernel

private theorem ok_root_3_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.l T4_7.r T5_10.l suffix1069 = some suffix1069 := by decide +kernel

private theorem ok_root_3_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.l T4_7.r T5_10.r suffix1069 = some suffix1069 := by decide +kernel

private theorem ok_root_3_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.r T4_7.l T5_10.l suffix1069 = some suffix1069 := by decide +kernel

private theorem ok_root_3_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.r T4_7.l T5_10.r suffix1069 = some suffix1069 := by decide +kernel

private theorem ok_root_3_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.r T4_7.r T5_10.l suffix1069 = some suffix1069 := by decide +kernel

private theorem ok_root_3_7_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.r T4_7.r T5_10.r suffix1069 = some suffix1069 := by decide +kernel

private theorem ok_root_3_7_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.l T4_7.l T5_10.l suffix1069 = some suffix1070 := by decide +kernel

private theorem ok_root_3_7_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.l T3_3.l T4_7.l T5_10.r suffix1070 = some suffix1080 := by decide +kernel

private theorem ok_root_3_7_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.l T4_7.r T5_10.l suffix1080 = some suffix1095 := by decide +kernel

private theorem ok_root_3_7_10_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.l suffix1096 = some suffix1097 := by decide +kernel

private theorem ok_root_3_7_10_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.r suffix1097 = some suffix1098 := by decide +kernel

private theorem ok_root_3_7_10_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.l suffix1098 = some suffix1099 := by decide +kernel

private theorem ok_root_3_7_10_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.r suffix1099 = some suffix1100 := by decide +kernel

private theorem ok_root_3_7_10_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.l suffix1100 = some suffix1101 := by decide +kernel

private theorem ok_root_3_7_10_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.r suffix1101 = some suffix1102 := by decide +kernel

private theorem ok_root_3_7_10_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.l suffix1102 = some suffix1103 := by decide +kernel

private theorem ok_root_3_7_10_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.r suffix1103 = some suffix1104 := by decide +kernel

private theorem ok_root_3_7_10_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.l suffix1104 = some suffix1105 := by decide +kernel

private theorem ok_root_3_7_10_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.r suffix1105 = some suffix1106 := by decide +kernel

private theorem ok_root_3_7_10_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.l suffix1106 = some suffix1107 := by decide +kernel

private theorem ok_root_3_7_10_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.r suffix1107 = some suffix1108 := by decide +kernel

private theorem ok_root_3_7_10_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.l suffix1108 = some suffix1109 := by decide +kernel

private theorem ok_root_3_7_10_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.r suffix1109 = some suffix1110 := by decide +kernel

private theorem ok_root_3_7_10_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.l suffix1110 = some suffix1111 := by decide +kernel

private theorem ok_root_3_7_10_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.r suffix1111 = some suffix1112 := by decide +kernel

private theorem ok_root_3_7_10_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.l suffix1112 = some suffix1145 := by decide +kernel

private theorem ok_root_3_7_10_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.r suffix1145 = some suffix1178 := by decide +kernel

private theorem ok_root_3_7_10_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.l suffix1178 = some suffix1211 := by decide +kernel

private theorem ok_root_3_7_10_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.r suffix1211 = some suffix1244 := by decide +kernel

private theorem ok_root_3_7_10_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.l suffix1244 = some suffix1245 := by decide +kernel

private theorem ok_root_3_7_10_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.r suffix1245 = some suffix1246 := by decide +kernel

private theorem ok_root_3_7_10_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.l suffix1246 = some suffix1247 := by decide +kernel

private theorem ok_root_3_7_10_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.r suffix1247 = some suffix1280 := by decide +kernel

private theorem ok_root_3_7_10_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.l suffix1280 = some suffix1305 := by decide +kernel

private theorem ok_root_3_7_10_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.r suffix1305 = some suffix1334 := by decide +kernel

private theorem ok_root_3_7_10_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.l suffix1334 = some suffix1366 := by decide +kernel

private theorem ok_root_3_7_10_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.r suffix1366 = some suffix1399 := by decide +kernel

private theorem ok_root_3_7_10_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.l suffix1399 = some suffix1400 := by decide +kernel

private theorem ok_root_3_7_10_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.r suffix1400 = some suffix1401 := by decide +kernel

private theorem ok_root_3_7_10_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.l suffix1401 = some suffix1402 := by decide +kernel

private theorem ok_root_3_7_10_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.r suffix1402 = some suffix1434 := by decide +kernel

private theorem ok_root_3_7_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.l T3_3.l T4_7.r T5_10.r suffix1095 = some suffix1434 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_8.l T3_3.l T4_7.r T5_10.r suffix1096 = some suffix1434
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1112)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
            · exact ok_root_3_7_10_b19_b0
            · exact ok_root_3_7_10_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1099)
            · exact ok_root_3_7_10_b19_b2
            · exact ok_root_3_7_10_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
            · exact ok_root_3_7_10_b19_b4
            · exact ok_root_3_7_10_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
            · exact ok_root_3_7_10_b19_b6
            · exact ok_root_3_7_10_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
            · exact ok_root_3_7_10_b19_b8
            · exact ok_root_3_7_10_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
            · exact ok_root_3_7_10_b19_b10
            · exact ok_root_3_7_10_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
            · exact ok_root_3_7_10_b19_b12
            · exact ok_root_3_7_10_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1111)
            · exact ok_root_3_7_10_b19_b14
            · exact ok_root_3_7_10_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1280)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
            · exact ok_root_3_7_10_b19_b16
            · exact ok_root_3_7_10_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_3_7_10_b19_b18
            · exact ok_root_3_7_10_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1245)
            · exact ok_root_3_7_10_b19_b20
            · exact ok_root_3_7_10_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1247)
            · exact ok_root_3_7_10_b19_b22
            · exact ok_root_3_7_10_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1305)
            · exact ok_root_3_7_10_b19_b24
            · exact ok_root_3_7_10_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1366)
            · exact ok_root_3_7_10_b19_b26
            · exact ok_root_3_7_10_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
            · exact ok_root_3_7_10_b19_b28
            · exact ok_root_3_7_10_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1402)
            · exact ok_root_3_7_10_b19_b30
            · exact ok_root_3_7_10_b19_b31

private theorem ok_root_3_7_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.r T4_7.l T5_10.l suffix1434 = some suffix1434 := by decide +kernel

private theorem ok_root_3_7_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.l T3_3.r T4_7.l T5_10.r suffix1434 = some suffix1435 := by decide +kernel

private theorem ok_root_3_7_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.r T4_7.r T5_10.l suffix1435 = some suffix1436 := by decide +kernel

private theorem ok_root_3_7_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.l T3_3.r T4_7.r T5_10.r suffix1436 = some suffix1447 := by decide +kernel

private theorem ok_root_3_7_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.r T3_3.l T4_7.l T5_10.l suffix1447 = some suffix1448 := by decide +kernel

private theorem ok_root_3_7_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.r T3_3.l T4_7.l T5_10.r suffix1448 = some suffix1449 := by decide +kernel

private theorem ok_root_3_7_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.r T3_3.l T4_7.r T5_10.l suffix1449 = some suffix1450 := by decide +kernel

private theorem ok_root_3_7_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.r T3_3.l T4_7.r T5_10.r suffix1450 = some suffix1460 := by decide +kernel

private theorem ok_root_3_7_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.r T3_3.r T4_7.l T5_10.l suffix1460 = some suffix1460 := by decide +kernel

private theorem ok_root_3_7_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.r T3_3.r T4_7.l T5_10.r suffix1460 = some suffix1460 := by decide +kernel

private theorem ok_root_3_7_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.r T3_3.r T4_7.r T5_10.l suffix1460 = some suffix1461 := by decide +kernel

private theorem ok_root_3_7_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.r T3_3.r T4_7.r T5_10.r suffix1461 = some suffix1464 := by decide +kernel

private theorem ok_root_3_7_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_3.v).add T4_7.v).add T5_10.v) T1_10 T2_8 T3_3 T4_7 T5_10 suffix1065 = some suffix1464 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_8 T3_3 T4_7 T5_10 suffix1066 = some suffix1464
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
            · exact ok_root_3_7_10_b0
            · exact ok_root_3_7_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1067)
            · exact ok_root_3_7_10_b2
            · exact ok_root_3_7_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1068)
            · exact ok_root_3_7_10_b4
            · exact ok_root_3_7_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1068)
            · exact ok_root_3_7_10_b6
            · exact ok_root_3_7_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
            · exact ok_root_3_7_10_b8
            · exact ok_root_3_7_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
            · exact ok_root_3_7_10_b10
            · exact ok_root_3_7_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
            · exact ok_root_3_7_10_b12
            · exact ok_root_3_7_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
            · exact ok_root_3_7_10_b14
            · exact ok_root_3_7_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
            · exact ok_root_3_7_10_b16
            · exact ok_root_3_7_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1095)
            · exact ok_root_3_7_10_b18
            · exact ok_root_3_7_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1434)
            · exact ok_root_3_7_10_b20
            · exact ok_root_3_7_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1436)
            · exact ok_root_3_7_10_b22
            · exact ok_root_3_7_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_3_7_10_b24
            · exact ok_root_3_7_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
            · exact ok_root_3_7_10_b26
            · exact ok_root_3_7_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
            · exact ok_root_3_7_10_b28
            · exact ok_root_3_7_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1461)
            · exact ok_root_3_7_10_b30
            · exact ok_root_3_7_10_b31

private theorem ok_root_3_7_11 : run_root_3_7 T5_11 suffix1464 = some suffix1672 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix1058 = some suffix1672 := by
  have h12 : allH [] run_root_3_7 suffix1672 = some suffix1672 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_3.v).add T4_8.v).add v.v) T1_10 T2_8 T3_3 T4_8 v

private theorem ok_root_3_8_0 : run_root_3_8 T5_0 suffix1672 = some suffix1679 := by decide +kernel

private theorem ok_root_3_8_1 : run_root_3_8 T5_1 suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_8_2 : run_root_3_8 T5_2 suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_8_3 : run_root_3_8 T5_3 suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_8_4 : run_root_3_8 T5_4 suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_8_5 : run_root_3_8 T5_5 suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_8_6 : run_root_3_8 T5_6 suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_8_7 : run_root_3_8 T5_7 suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_8_8 : run_root_3_8 T5_8 suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_8_9 : run_root_3_8 T5_9 suffix1679 = some suffix1680 := by decide +kernel

private theorem ok_root_3_8_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.l T4_8.l T5_10.l suffix1681 = some suffix1682 := by decide +kernel

private theorem ok_root_3_8_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.l T4_8.l T5_10.r suffix1682 = some suffix1683 := by decide +kernel

private theorem ok_root_3_8_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.l T4_8.r T5_10.l suffix1683 = some suffix1683 := by decide +kernel

private theorem ok_root_3_8_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.l T4_8.r T5_10.r suffix1683 = some suffix1684 := by decide +kernel

private theorem ok_root_3_8_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.r T4_8.l T5_10.l suffix1684 = some suffix1684 := by decide +kernel

private theorem ok_root_3_8_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.r T4_8.l T5_10.r suffix1684 = some suffix1685 := by decide +kernel

private theorem ok_root_3_8_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.r T4_8.r T5_10.l suffix1685 = some suffix1685 := by decide +kernel

private theorem ok_root_3_8_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.r T4_8.r T5_10.r suffix1685 = some suffix1686 := by decide +kernel

private theorem ok_root_3_8_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.l T4_8.l T5_10.l suffix1686 = some suffix1686 := by decide +kernel

private theorem ok_root_3_8_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.l T4_8.l T5_10.r suffix1686 = some suffix1686 := by decide +kernel

private theorem ok_root_3_8_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.l T4_8.r T5_10.l suffix1686 = some suffix1686 := by decide +kernel

private theorem ok_root_3_8_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.l T4_8.r T5_10.r suffix1686 = some suffix1686 := by decide +kernel

private theorem ok_root_3_8_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.r T4_8.l T5_10.l suffix1686 = some suffix1686 := by decide +kernel

private theorem ok_root_3_8_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.r T4_8.l T5_10.r suffix1686 = some suffix1686 := by decide +kernel

private theorem ok_root_3_8_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.r T4_8.r T5_10.l suffix1686 = some suffix1686 := by decide +kernel

private theorem ok_root_3_8_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.r T4_8.r T5_10.r suffix1686 = some suffix1686 := by decide +kernel

private theorem ok_root_3_8_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.l T4_8.l T5_10.l suffix1686 = some suffix1687 := by decide +kernel

private theorem ok_root_3_8_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.l suffix1688 = some suffix1689 := by decide +kernel

private theorem ok_root_3_8_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.r suffix1689 = some suffix1722 := by decide +kernel

private theorem ok_root_3_8_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.l suffix1722 = some suffix1723 := by decide +kernel

private theorem ok_root_3_8_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.r suffix1723 = some suffix1724 := by decide +kernel

private theorem ok_root_3_8_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.l suffix1724 = some suffix1725 := by decide +kernel

private theorem ok_root_3_8_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.r suffix1725 = some suffix1726 := by decide +kernel

private theorem ok_root_3_8_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.l suffix1726 = some suffix1727 := by decide +kernel

private theorem ok_root_3_8_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.r suffix1727 = some suffix1728 := by decide +kernel

private theorem ok_root_3_8_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.l suffix1728 = some suffix1729 := by decide +kernel

private theorem ok_root_3_8_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.r suffix1729 = some suffix1730 := by decide +kernel

private theorem ok_root_3_8_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_8.l.r T5_10.r.l suffix1730 = some suffix1730 := by decide +kernel

private theorem ok_root_3_8_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_8.l.r T5_10.r.r suffix1730 = some suffix1731 := by decide +kernel

private theorem ok_root_3_8_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_8.l.l T5_10.r.l suffix1731 = some suffix1732 := by decide +kernel

private theorem ok_root_3_8_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_8.l.l T5_10.r.r suffix1732 = some suffix1733 := by decide +kernel

private theorem ok_root_3_8_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_8.l.r T5_10.r.l suffix1733 = some suffix1734 := by decide +kernel

private theorem ok_root_3_8_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_8.l.r T5_10.r.r suffix1734 = some suffix1735 := by decide +kernel

private theorem ok_root_3_8_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.l suffix1735 = some suffix1768 := by decide +kernel

private theorem ok_root_3_8_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.r suffix1768 = some suffix1801 := by decide +kernel

private theorem ok_root_3_8_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.l suffix1801 = some suffix1802 := by decide +kernel

private theorem ok_root_3_8_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.r suffix1802 = some suffix1835 := by decide +kernel

private theorem ok_root_3_8_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.l suffix1835 = some suffix1836 := by decide +kernel

private theorem ok_root_3_8_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.r suffix1836 = some suffix1869 := by decide +kernel

private theorem ok_root_3_8_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.l suffix1869 = some suffix1870 := by decide +kernel

private theorem ok_root_3_8_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.r suffix1870 = some suffix1903 := by decide +kernel

private theorem ok_root_3_8_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.l suffix1903 = some suffix1904 := by decide +kernel

private theorem ok_root_3_8_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.r suffix1904 = some suffix1937 := by decide +kernel

private theorem ok_root_3_8_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_8.l.r T5_10.r.l suffix1937 = some suffix1938 := by decide +kernel

private theorem ok_root_3_8_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_8.l.r T5_10.r.r suffix1938 = some suffix1967 := by decide +kernel

private theorem ok_root_3_8_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_8.l.l T5_10.r.l suffix1967 = some suffix1968 := by decide +kernel

private theorem ok_root_3_8_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_8.l.l T5_10.r.r suffix1968 = some suffix2001 := by decide +kernel

private theorem ok_root_3_8_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_8.l.r T5_10.r.l suffix2001 = some suffix2002 := by decide +kernel

private theorem ok_root_3_8_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_8.l.r T5_10.r.r suffix2002 = some suffix2035 := by decide +kernel

private theorem ok_root_3_8_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_8.l T3_3.l T4_8.l T5_10.r suffix1687 = some suffix2035 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_8.l T3_3.l T4_8.l T5_10.r suffix1688 = some suffix2035
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1689)
            · exact ok_root_3_8_10_b17_b0
            · exact ok_root_3_8_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
            · exact ok_root_3_8_10_b17_b2
            · exact ok_root_3_8_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1725)
            · exact ok_root_3_8_10_b17_b4
            · exact ok_root_3_8_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
            · exact ok_root_3_8_10_b17_b6
            · exact ok_root_3_8_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1731)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
            · exact ok_root_3_8_10_b17_b8
            · exact ok_root_3_8_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1730)
            · exact ok_root_3_8_10_b17_b10
            · exact ok_root_3_8_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1732)
            · exact ok_root_3_8_10_b17_b12
            · exact ok_root_3_8_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1734)
            · exact ok_root_3_8_10_b17_b14
            · exact ok_root_3_8_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1903)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1768)
            · exact ok_root_3_8_10_b17_b16
            · exact ok_root_3_8_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1802)
            · exact ok_root_3_8_10_b17_b18
            · exact ok_root_3_8_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1836)
            · exact ok_root_3_8_10_b17_b20
            · exact ok_root_3_8_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1870)
            · exact ok_root_3_8_10_b17_b22
            · exact ok_root_3_8_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1904)
            · exact ok_root_3_8_10_b17_b24
            · exact ok_root_3_8_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1938)
            · exact ok_root_3_8_10_b17_b26
            · exact ok_root_3_8_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1968)
            · exact ok_root_3_8_10_b17_b28
            · exact ok_root_3_8_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2002)
            · exact ok_root_3_8_10_b17_b30
            · exact ok_root_3_8_10_b17_b31

private theorem ok_root_3_8_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.l T4_8.r T5_10.l suffix2035 = some suffix2035 := by decide +kernel

private theorem ok_root_3_8_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_8.l T3_3.l T4_8.r T5_10.r suffix2035 = some suffix2048 := by decide +kernel

private theorem ok_root_3_8_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.r T4_8.l T5_10.l suffix2048 = some suffix2049 := by decide +kernel

private theorem ok_root_3_8_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_8.l T3_3.r T4_8.l T5_10.r suffix2049 = some suffix2156 := by decide +kernel

private theorem ok_root_3_8_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.r T4_8.r T5_10.l suffix2156 = some suffix2156 := by decide +kernel

private theorem ok_root_3_8_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_8.l T3_3.r T4_8.r T5_10.r suffix2156 = some suffix2166 := by decide +kernel

private theorem ok_root_3_8_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_8.r T3_3.l T4_8.l T5_10.l suffix2166 = some suffix2167 := by decide +kernel

private theorem ok_root_3_8_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_8.r T3_3.l T4_8.l T5_10.r suffix2167 = some suffix2180 := by decide +kernel

private theorem ok_root_3_8_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_8.r T3_3.l T4_8.r T5_10.l suffix2180 = some suffix2180 := by decide +kernel

private theorem ok_root_3_8_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_8.r T3_3.l T4_8.r T5_10.r suffix2180 = some suffix2182 := by decide +kernel

private theorem ok_root_3_8_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_8.r T3_3.r T4_8.l T5_10.l suffix2182 = some suffix2183 := by decide +kernel

private theorem ok_root_3_8_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_8.r T3_3.r T4_8.l T5_10.r suffix2183 = some suffix2193 := by decide +kernel

private theorem ok_root_3_8_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_8.r T3_3.r T4_8.r T5_10.l suffix2193 = some suffix2193 := by decide +kernel

private theorem ok_root_3_8_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_8.r T3_3.r T4_8.r T5_10.r suffix2193 = some suffix2196 := by decide +kernel

private theorem ok_root_3_8_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_3.v).add T4_8.v).add T5_10.v) T1_10 T2_8 T3_3 T4_8 T5_10 suffix1680 = some suffix2196 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_8 T3_3 T4_8 T5_10 suffix1681 = some suffix2196
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
            · exact ok_root_3_8_10_b0
            · exact ok_root_3_8_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1683)
            · exact ok_root_3_8_10_b2
            · exact ok_root_3_8_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
            · exact ok_root_3_8_10_b4
            · exact ok_root_3_8_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1685)
            · exact ok_root_3_8_10_b6
            · exact ok_root_3_8_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
            · exact ok_root_3_8_10_b8
            · exact ok_root_3_8_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
            · exact ok_root_3_8_10_b10
            · exact ok_root_3_8_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
            · exact ok_root_3_8_10_b12
            · exact ok_root_3_8_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
            · exact ok_root_3_8_10_b14
            · exact ok_root_3_8_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2166)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1687)
            · exact ok_root_3_8_10_b16
            · exact ok_root_3_8_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2035)
            · exact ok_root_3_8_10_b18
            · exact ok_root_3_8_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_3_8_10_b20
            · exact ok_root_3_8_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2156)
            · exact ok_root_3_8_10_b22
            · exact ok_root_3_8_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2182)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2167)
            · exact ok_root_3_8_10_b24
            · exact ok_root_3_8_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2180)
            · exact ok_root_3_8_10_b26
            · exact ok_root_3_8_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2183)
            · exact ok_root_3_8_10_b28
            · exact ok_root_3_8_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
            · exact ok_root_3_8_10_b30
            · exact ok_root_3_8_10_b31

private theorem ok_root_3_8_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_8.l T3_3.l T4_8.l T5_11.l suffix2197 = some suffix2198 := by decide +kernel

private theorem ok_root_3_8_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_8.l T3_3.l T4_8.l T5_11.r suffix2198 = some suffix2199 := by decide +kernel

private theorem ok_root_3_8_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_8.l T3_3.l T4_8.r T5_11.l suffix2199 = some suffix2200 := by decide +kernel

private theorem ok_root_3_8_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_8.l T3_3.l T4_8.r T5_11.r suffix2200 = some suffix2201 := by decide +kernel

private theorem ok_root_3_8_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_8.l T3_3.r T4_8.l T5_11.l suffix2201 = some suffix2202 := by decide +kernel

private theorem ok_root_3_8_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_8.l T3_3.r T4_8.l T5_11.r suffix2202 = some suffix2203 := by decide +kernel

private theorem ok_root_3_8_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_8.l T3_3.r T4_8.r T5_11.l suffix2203 = some suffix2204 := by decide +kernel

private theorem ok_root_3_8_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_8.l T3_3.r T4_8.r T5_11.r suffix2204 = some suffix2205 := by decide +kernel

private theorem ok_root_3_8_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_8.r T3_3.l T4_8.l T5_11.l suffix2205 = some suffix2206 := by decide +kernel

private theorem ok_root_3_8_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_8.r T3_3.l T4_8.l T5_11.r suffix2206 = some suffix2206 := by decide +kernel

private theorem ok_root_3_8_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_8.r T3_3.l T4_8.r T5_11.l suffix2206 = some suffix2206 := by decide +kernel

private theorem ok_root_3_8_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_8.r T3_3.l T4_8.r T5_11.r suffix2206 = some suffix2206 := by decide +kernel

private theorem ok_root_3_8_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_8.r T3_3.r T4_8.l T5_11.l suffix2206 = some suffix2206 := by decide +kernel

private theorem ok_root_3_8_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_8.r T3_3.r T4_8.l T5_11.r suffix2206 = some suffix2206 := by decide +kernel

private theorem ok_root_3_8_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_8.r T3_3.r T4_8.r T5_11.l suffix2206 = some suffix2207 := by decide +kernel

private theorem ok_root_3_8_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_8.r T3_3.r T4_8.r T5_11.r suffix2207 = some suffix2208 := by decide +kernel

private theorem ok_root_3_8_11_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_8.l.l T5_11.l.l suffix2209 = some suffix2242 := by decide +kernel

private theorem ok_root_3_8_11_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_8.l.l T5_11.l.r suffix2242 = some suffix2273 := by decide +kernel

private theorem ok_root_3_8_11_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_8.l.r T5_11.l.l suffix2273 = some suffix2306 := by decide +kernel

private theorem ok_root_3_8_11_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_8.l.r T5_11.l.r suffix2306 = some suffix2337 := by decide +kernel

private theorem ok_root_3_8_11_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_8.l.l T5_11.l.l suffix2337 = some suffix2370 := by decide +kernel

private theorem ok_root_3_8_11_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_8.l.l T5_11.l.r suffix2370 = some suffix2371 := by decide +kernel

private theorem ok_root_3_8_11_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_8.l.r T5_11.l.l suffix2371 = some suffix2404 := by decide +kernel

private theorem ok_root_3_8_11_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_8.l.r T5_11.l.r suffix2404 = some suffix2437 := by decide +kernel

private theorem ok_root_3_8_11_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_8.l.l T5_11.l.l suffix2437 = some suffix2438 := by decide +kernel

private theorem ok_root_3_8_11_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_8.l.l T5_11.l.r suffix2438 = some suffix2439 := by decide +kernel

private theorem ok_root_3_8_11_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_8.l.r T5_11.l.l suffix2439 = some suffix2440 := by decide +kernel

private theorem ok_root_3_8_11_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_8.l.r T5_11.l.r suffix2440 = some suffix2441 := by decide +kernel

private theorem ok_root_3_8_11_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_8.l.l T5_11.l.l suffix2441 = some suffix2442 := by decide +kernel

private theorem ok_root_3_8_11_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_8.l.l T5_11.l.r suffix2442 = some suffix2443 := by decide +kernel

private theorem ok_root_3_8_11_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_8.l.r T5_11.l.l suffix2443 = some suffix2444 := by decide +kernel

private theorem ok_root_3_8_11_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_8.l.r T5_11.l.r suffix2444 = some suffix2445 := by decide +kernel

private theorem ok_root_3_8_11_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_8.l.l T5_11.l.l suffix2445 = some suffix2478 := by decide +kernel

private theorem ok_root_3_8_11_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_8.l.l T5_11.l.r suffix2478 = some suffix2511 := by decide +kernel

private theorem ok_root_3_8_11_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_8.l.r T5_11.l.l suffix2511 = some suffix2544 := by decide +kernel

private theorem ok_root_3_8_11_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_8.l.r T5_11.l.r suffix2544 = some suffix2577 := by decide +kernel

private theorem ok_root_3_8_11_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_8.l.l T5_11.l.l suffix2577 = some suffix2610 := by decide +kernel

private theorem ok_root_3_8_11_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_8.l.l T5_11.l.r suffix2610 = some suffix2643 := by decide +kernel

private theorem ok_root_3_8_11_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_8.l.r T5_11.l.l suffix2643 = some suffix2676 := by decide +kernel

private theorem ok_root_3_8_11_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_8.l.r T5_11.l.r suffix2676 = some suffix2709 := by decide +kernel

private theorem ok_root_3_8_11_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_8.l.l T5_11.l.l suffix2709 = some suffix2742 := by decide +kernel

private theorem ok_root_3_8_11_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_8.l.l T5_11.l.r suffix2742 = some suffix2743 := by decide +kernel

private theorem ok_root_3_8_11_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_8.l.r T5_11.l.l suffix2743 = some suffix2776 := by decide +kernel

private theorem ok_root_3_8_11_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_8.l.r T5_11.l.r suffix2776 = some suffix2809 := by decide +kernel

private theorem ok_root_3_8_11_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_8.l.l T5_11.l.l suffix2809 = some suffix2842 := by decide +kernel

private theorem ok_root_3_8_11_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_8.l.l T5_11.l.r suffix2842 = some suffix2874 := by decide +kernel

private theorem ok_root_3_8_11_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_8.l.r T5_11.l.l suffix2874 = some suffix2907 := by decide +kernel

private theorem ok_root_3_8_11_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_8.l.r T5_11.l.r suffix2907 = some suffix2940 := by decide +kernel

private theorem ok_root_3_8_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_8.l T3_3.l T4_8.l T5_11.l suffix2208 = some suffix2940 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_8.l T3_3.l T4_8.l T5_11.l suffix2209 = some suffix2940
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2445)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2437)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2242)
            · exact ok_root_3_8_11_b16_b0
            · exact ok_root_3_8_11_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2306)
            · exact ok_root_3_8_11_b16_b2
            · exact ok_root_3_8_11_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2370)
            · exact ok_root_3_8_11_b16_b4
            · exact ok_root_3_8_11_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2404)
            · exact ok_root_3_8_11_b16_b6
            · exact ok_root_3_8_11_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2441)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2438)
            · exact ok_root_3_8_11_b16_b8
            · exact ok_root_3_8_11_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2440)
            · exact ok_root_3_8_11_b16_b10
            · exact ok_root_3_8_11_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2442)
            · exact ok_root_3_8_11_b16_b12
            · exact ok_root_3_8_11_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2444)
            · exact ok_root_3_8_11_b16_b14
            · exact ok_root_3_8_11_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2478)
            · exact ok_root_3_8_11_b16_b16
            · exact ok_root_3_8_11_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2544)
            · exact ok_root_3_8_11_b16_b18
            · exact ok_root_3_8_11_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2610)
            · exact ok_root_3_8_11_b16_b20
            · exact ok_root_3_8_11_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
            · exact ok_root_3_8_11_b16_b22
            · exact ok_root_3_8_11_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2809)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
            · exact ok_root_3_8_11_b16_b24
            · exact ok_root_3_8_11_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2776)
            · exact ok_root_3_8_11_b16_b26
            · exact ok_root_3_8_11_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
            · exact ok_root_3_8_11_b16_b28
            · exact ok_root_3_8_11_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
            · exact ok_root_3_8_11_b16_b30
            · exact ok_root_3_8_11_b16_b31

private theorem ok_root_3_8_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_8.l T3_3.l T4_8.l T5_11.r suffix2940 = some suffix3028 := by decide +kernel

private theorem ok_root_3_8_11_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.l suffix3029 = some suffix3046 := by decide +kernel

private theorem ok_root_3_8_11_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.r suffix3046 = some suffix3065 := by decide +kernel

private theorem ok_root_3_8_11_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.l suffix3065 = some suffix3066 := by decide +kernel

private theorem ok_root_3_8_11_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.r suffix3066 = some suffix3067 := by decide +kernel

private theorem ok_root_3_8_11_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.l suffix3067 = some suffix3090 := by decide +kernel

private theorem ok_root_3_8_11_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.r suffix3090 = some suffix3118 := by decide +kernel

private theorem ok_root_3_8_11_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.l suffix3118 = some suffix3119 := by decide +kernel

private theorem ok_root_3_8_11_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.r suffix3119 = some suffix3120 := by decide +kernel

private theorem ok_root_3_8_11_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.l suffix3120 = some suffix3121 := by decide +kernel

private theorem ok_root_3_8_11_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.r suffix3121 = some suffix3122 := by decide +kernel

private theorem ok_root_3_8_11_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.l suffix3122 = some suffix3122 := by decide +kernel

private theorem ok_root_3_8_11_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.r suffix3122 = some suffix3122 := by decide +kernel

private theorem ok_root_3_8_11_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.l suffix3122 = some suffix3123 := by decide +kernel

private theorem ok_root_3_8_11_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.r suffix3123 = some suffix3124 := by decide +kernel

private theorem ok_root_3_8_11_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.l suffix3124 = some suffix3125 := by decide +kernel

private theorem ok_root_3_8_11_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.r suffix3125 = some suffix3126 := by decide +kernel

private theorem ok_root_3_8_11_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.l suffix3126 = some suffix3158 := by decide +kernel

private theorem ok_root_3_8_11_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.r suffix3158 = some suffix3191 := by decide +kernel

private theorem ok_root_3_8_11_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.l suffix3191 = some suffix3192 := by decide +kernel

private theorem ok_root_3_8_11_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.r suffix3192 = some suffix3199 := by decide +kernel

private theorem ok_root_3_8_11_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.l suffix3199 = some suffix3232 := by decide +kernel

private theorem ok_root_3_8_11_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.r suffix3232 = some suffix3265 := by decide +kernel

private theorem ok_root_3_8_11_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.l suffix3265 = some suffix3278 := by decide +kernel

private theorem ok_root_3_8_11_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.r suffix3278 = some suffix3298 := by decide +kernel

private theorem ok_root_3_8_11_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.l suffix3298 = some suffix3318 := by decide +kernel

private theorem ok_root_3_8_11_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.r suffix3318 = some suffix3319 := by decide +kernel

private theorem ok_root_3_8_11_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.l suffix3319 = some suffix3320 := by decide +kernel

private theorem ok_root_3_8_11_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.r suffix3320 = some suffix3321 := by decide +kernel

private theorem ok_root_3_8_11_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.l suffix3321 = some suffix3353 := by decide +kernel

private theorem ok_root_3_8_11_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.r suffix3353 = some suffix3386 := by decide +kernel

private theorem ok_root_3_8_11_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.l suffix3386 = some suffix3387 := by decide +kernel

private theorem ok_root_3_8_11_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.r suffix3387 = some suffix3404 := by decide +kernel

private theorem ok_root_3_8_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_8.l T3_3.l T4_8.r T5_11.l suffix3028 = some suffix3404 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_8.l T3_3.l T4_8.r T5_11.l suffix3029 = some suffix3404
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3120)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3067)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3046)
            · exact ok_root_3_8_11_b18_b0
            · exact ok_root_3_8_11_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3066)
            · exact ok_root_3_8_11_b18_b2
            · exact ok_root_3_8_11_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3090)
            · exact ok_root_3_8_11_b18_b4
            · exact ok_root_3_8_11_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3119)
            · exact ok_root_3_8_11_b18_b6
            · exact ok_root_3_8_11_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3121)
            · exact ok_root_3_8_11_b18_b8
            · exact ok_root_3_8_11_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
            · exact ok_root_3_8_11_b18_b10
            · exact ok_root_3_8_11_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3123)
            · exact ok_root_3_8_11_b18_b12
            · exact ok_root_3_8_11_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3125)
            · exact ok_root_3_8_11_b18_b14
            · exact ok_root_3_8_11_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3298)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3199)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
            · exact ok_root_3_8_11_b18_b16
            · exact ok_root_3_8_11_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3192)
            · exact ok_root_3_8_11_b18_b18
            · exact ok_root_3_8_11_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3232)
            · exact ok_root_3_8_11_b18_b20
            · exact ok_root_3_8_11_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3278)
            · exact ok_root_3_8_11_b18_b22
            · exact ok_root_3_8_11_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3318)
            · exact ok_root_3_8_11_b18_b24
            · exact ok_root_3_8_11_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3320)
            · exact ok_root_3_8_11_b18_b26
            · exact ok_root_3_8_11_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3353)
            · exact ok_root_3_8_11_b18_b28
            · exact ok_root_3_8_11_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3387)
            · exact ok_root_3_8_11_b18_b30
            · exact ok_root_3_8_11_b18_b31

private theorem ok_root_3_8_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_8.l T3_3.l T4_8.r T5_11.r suffix3404 = some suffix3522 := by decide +kernel

private theorem ok_root_3_8_11_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.l suffix3523 = some suffix3524 := by decide +kernel

private theorem ok_root_3_8_11_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.r suffix3524 = some suffix3525 := by decide +kernel

private theorem ok_root_3_8_11_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.l suffix3525 = some suffix3526 := by decide +kernel

private theorem ok_root_3_8_11_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.r suffix3526 = some suffix3527 := by decide +kernel

private theorem ok_root_3_8_11_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.l suffix3527 = some suffix3528 := by decide +kernel

private theorem ok_root_3_8_11_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.r suffix3528 = some suffix3528 := by decide +kernel

private theorem ok_root_3_8_11_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.l suffix3528 = some suffix3529 := by decide +kernel

private theorem ok_root_3_8_11_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.r suffix3529 = some suffix3530 := by decide +kernel

private theorem ok_root_3_8_11_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.l suffix3530 = some suffix3531 := by decide +kernel

private theorem ok_root_3_8_11_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.r suffix3531 = some suffix3532 := by decide +kernel

private theorem ok_root_3_8_11_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.r T3_3.r.l T4_8.l.r T5_11.l.l suffix3532 = some suffix3533 := by decide +kernel

private theorem ok_root_3_8_11_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.r T3_3.r.l T4_8.l.r T5_11.l.r suffix3533 = some suffix3534 := by decide +kernel

private theorem ok_root_3_8_11_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.r T3_3.r.r T4_8.l.l T5_11.l.l suffix3534 = some suffix3534 := by decide +kernel

private theorem ok_root_3_8_11_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.r T3_3.r.r T4_8.l.l T5_11.l.r suffix3534 = some suffix3534 := by decide +kernel

private theorem ok_root_3_8_11_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_8.l.r T3_3.r.r T4_8.l.r T5_11.l.l suffix3534 = some suffix3535 := by decide +kernel

private theorem ok_root_3_8_11_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_8.l.r T3_3.r.r T4_8.l.r T5_11.l.r suffix3535 = some suffix3536 := by decide +kernel

private theorem ok_root_3_8_11_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.l suffix3536 = some suffix3569 := by decide +kernel

private theorem ok_root_3_8_11_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.r suffix3569 = some suffix3587 := by decide +kernel

private theorem ok_root_3_8_11_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.l suffix3587 = some suffix3620 := by decide +kernel

private theorem ok_root_3_8_11_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.r suffix3620 = some suffix3652 := by decide +kernel

private theorem ok_root_3_8_11_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.l suffix3652 = some suffix3653 := by decide +kernel

private theorem ok_root_3_8_11_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.r suffix3653 = some suffix3654 := by decide +kernel

private theorem ok_root_3_8_11_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.l suffix3654 = some suffix3655 := by decide +kernel

private theorem ok_root_3_8_11_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.r suffix3655 = some suffix3656 := by decide +kernel

private theorem ok_root_3_8_11_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.l suffix3656 = some suffix3687 := by decide +kernel

private theorem ok_root_3_8_11_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.r suffix3687 = some suffix3710 := by decide +kernel

private theorem ok_root_3_8_11_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.r T3_3.r.l T4_8.l.r T5_11.l.l suffix3710 = some suffix3743 := by decide +kernel

private theorem ok_root_3_8_11_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.r T3_3.r.l T4_8.l.r T5_11.l.r suffix3743 = some suffix3776 := by decide +kernel

private theorem ok_root_3_8_11_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.r T3_3.r.r T4_8.l.l T5_11.l.l suffix3776 = some suffix3777 := by decide +kernel

private theorem ok_root_3_8_11_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.r T3_3.r.r T4_8.l.l T5_11.l.r suffix3777 = some suffix3778 := by decide +kernel

private theorem ok_root_3_8_11_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_8.l.r T3_3.r.r T4_8.l.r T5_11.l.l suffix3778 = some suffix3779 := by decide +kernel

private theorem ok_root_3_8_11_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_8.l.r T3_3.r.r T4_8.l.r T5_11.l.r suffix3779 = some suffix3780 := by decide +kernel

private theorem ok_root_3_8_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_8.l T3_3.r T4_8.l T5_11.l suffix3522 = some suffix3780 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_8.l T3_3.r T4_8.l T5_11.l suffix3523 = some suffix3780
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3530)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3527)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3524)
            · exact ok_root_3_8_11_b20_b0
            · exact ok_root_3_8_11_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
            · exact ok_root_3_8_11_b20_b2
            · exact ok_root_3_8_11_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
            · exact ok_root_3_8_11_b20_b4
            · exact ok_root_3_8_11_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3529)
            · exact ok_root_3_8_11_b20_b6
            · exact ok_root_3_8_11_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3534)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3531)
            · exact ok_root_3_8_11_b20_b8
            · exact ok_root_3_8_11_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3533)
            · exact ok_root_3_8_11_b20_b10
            · exact ok_root_3_8_11_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3534)
            · exact ok_root_3_8_11_b20_b12
            · exact ok_root_3_8_11_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3535)
            · exact ok_root_3_8_11_b20_b14
            · exact ok_root_3_8_11_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3656)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3569)
            · exact ok_root_3_8_11_b20_b16
            · exact ok_root_3_8_11_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3620)
            · exact ok_root_3_8_11_b20_b18
            · exact ok_root_3_8_11_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
            · exact ok_root_3_8_11_b20_b20
            · exact ok_root_3_8_11_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3655)
            · exact ok_root_3_8_11_b20_b22
            · exact ok_root_3_8_11_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3776)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3687)
            · exact ok_root_3_8_11_b20_b24
            · exact ok_root_3_8_11_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3743)
            · exact ok_root_3_8_11_b20_b26
            · exact ok_root_3_8_11_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3777)
            · exact ok_root_3_8_11_b20_b28
            · exact ok_root_3_8_11_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3779)
            · exact ok_root_3_8_11_b20_b30
            · exact ok_root_3_8_11_b20_b31

private theorem ok_root_3_8_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_8.l T3_3.r T4_8.l T5_11.r suffix3780 = some suffix3802 := by decide +kernel

private theorem ok_root_3_8_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_8.l T3_3.r T4_8.r T5_11.l suffix3802 = some suffix4024 := by decide +kernel

private theorem ok_root_3_8_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_8.l T3_3.r T4_8.r T5_11.r suffix4024 = some suffix4119 := by decide +kernel

private theorem ok_root_3_8_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_8.r T3_3.l T4_8.l T5_11.l suffix4119 = some suffix4163 := by decide +kernel

private theorem ok_root_3_8_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_8.r T3_3.l T4_8.l T5_11.r suffix4163 = some suffix4164 := by decide +kernel

private theorem ok_root_3_8_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_8.r T3_3.l T4_8.r T5_11.l suffix4164 = some suffix4175 := by decide +kernel

private theorem ok_root_3_8_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_8.r T3_3.l T4_8.r T5_11.r suffix4175 = some suffix4176 := by decide +kernel

private theorem ok_root_3_8_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_8.r T3_3.r T4_8.l T5_11.l suffix4176 = some suffix4193 := by decide +kernel

private theorem ok_root_3_8_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_8.r T3_3.r T4_8.l T5_11.r suffix4193 = some suffix4197 := by decide +kernel

private theorem ok_root_3_8_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_8.r T3_3.r T4_8.r T5_11.l suffix4197 = some suffix4216 := by decide +kernel

private theorem ok_root_3_8_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_8.r T3_3.r T4_8.r T5_11.r suffix4216 = some suffix4229 := by decide +kernel

private theorem ok_root_3_8_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_3.v).add T4_8.v).add T5_11.v) T1_10 T2_8 T3_3 T4_8 T5_11 suffix2196 = some suffix4229 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_8 T3_3 T4_8 T5_11 suffix2197 = some suffix4229
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2205)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2201)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
            · exact ok_root_3_8_11_b0
            · exact ok_root_3_8_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2200)
            · exact ok_root_3_8_11_b2
            · exact ok_root_3_8_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2202)
            · exact ok_root_3_8_11_b4
            · exact ok_root_3_8_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2204)
            · exact ok_root_3_8_11_b6
            · exact ok_root_3_8_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
            · exact ok_root_3_8_11_b8
            · exact ok_root_3_8_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
            · exact ok_root_3_8_11_b10
            · exact ok_root_3_8_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
            · exact ok_root_3_8_11_b12
            · exact ok_root_3_8_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2207)
            · exact ok_root_3_8_11_b14
            · exact ok_root_3_8_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3522)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2940)
            · exact ok_root_3_8_11_b16
            · exact ok_root_3_8_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3404)
            · exact ok_root_3_8_11_b18
            · exact ok_root_3_8_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3780)
            · exact ok_root_3_8_11_b20
            · exact ok_root_3_8_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4024)
            · exact ok_root_3_8_11_b22
            · exact ok_root_3_8_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4176)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
            · exact ok_root_3_8_11_b24
            · exact ok_root_3_8_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
            · exact ok_root_3_8_11_b26
            · exact ok_root_3_8_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4193)
            · exact ok_root_3_8_11_b28
            · exact ok_root_3_8_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4216)
            · exact ok_root_3_8_11_b30
            · exact ok_root_3_8_11_b31

private theorem ok_root_3_8 : run_root_3 T4_8 suffix1672 = some suffix4229 := by
  have h12 : allH [] run_root_3_8 suffix4229 = some suffix4229 := rfl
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

private theorem ok_root_3_9 : run_root_3 T4_9 suffix4229 = some suffix4262 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix4262 = some suffix4262 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix4262 = some suffix4262 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1056 = some suffix4262 := by
  have h12 : allH [] run_root_3 suffix4262 = some suffix4262 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix4262 = some suffix4307 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix4307 = some suffix4312 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4312 = some suffix4313 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4313 = some suffix4317 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4317 = some suffix4333 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4333 = some suffix4365 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4365 = some suffix4380 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4380 = some suffix4390 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_8.v) T1_10 T2_8 L3 L4 L5 suffix0 = some suffix4390 := by
  have h12 : allH [] run_root suffix4390 = some suffix4390 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_08

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_10_8 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_8 L3 L4 L5 hs_10_8 = true := by
  rw [Replay10_08.original]
  exact Replay10_08.checked
#print axioms sub2_10_8
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_10_8 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
