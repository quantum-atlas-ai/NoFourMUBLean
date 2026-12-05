import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell06_00
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_0.v).add v.v) T1_6 T2_0 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix11 = some suffix32 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_0.v).add T3_2.v).add v.v) T1_6 T2_0 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix32 = some suffix32 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix32 = some suffix34 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix34 = some suffix44 := by decide +kernel

private noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_2.v).add T4_3.v).add v.v) T1_6 T2_0 T3_2 T4_3 v

private theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix44 = some suffix48 := by decide +kernel

private theorem ok_root_2_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_2.l T4_3.l T5_2.l suffix49 = some suffix50 := by decide +kernel

private theorem ok_root_2_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_2.l T4_3.l T5_2.r suffix50 = some suffix51 := by decide +kernel

private theorem ok_root_2_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_2.l T4_3.r T5_2.l suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_2_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_2.l T4_3.r T5_2.r suffix51 = some suffix52 := by decide +kernel

private theorem ok_root_2_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_2.r T4_3.l T5_2.l suffix52 = some suffix53 := by decide +kernel

private theorem ok_root_2_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_2.r T4_3.l T5_2.r suffix53 = some suffix54 := by decide +kernel

private theorem ok_root_2_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_2.r T4_3.r T5_2.l suffix54 = some suffix55 := by decide +kernel

private theorem ok_root_2_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_2.r T4_3.r T5_2.r suffix55 = some suffix56 := by decide +kernel

private theorem ok_root_2_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_2.l T4_3.l T5_2.l suffix56 = some suffix56 := by decide +kernel

private theorem ok_root_2_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_2.l T4_3.l T5_2.r suffix56 = some suffix56 := by decide +kernel

private theorem ok_root_2_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_2.l T4_3.r T5_2.l suffix56 = some suffix56 := by decide +kernel

private theorem ok_root_2_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_2.l T4_3.r T5_2.r suffix56 = some suffix56 := by decide +kernel

private theorem ok_root_2_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_2.r T4_3.l T5_2.l suffix56 = some suffix56 := by decide +kernel

private theorem ok_root_2_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_2.r T4_3.l T5_2.r suffix56 = some suffix56 := by decide +kernel

private theorem ok_root_2_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_2.r T4_3.r T5_2.l suffix56 = some suffix56 := by decide +kernel

private theorem ok_root_2_3_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_2.r T4_3.r T5_2.r suffix56 = some suffix56 := by decide +kernel

private theorem ok_root_2_3_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_2.l T4_3.l T5_2.l suffix56 = some suffix64 := by decide +kernel

private theorem ok_root_2_3_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_2.l T4_3.l T5_2.r suffix64 = some suffix77 := by decide +kernel

private theorem ok_root_2_3_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_2.l T4_3.r T5_2.l suffix77 = some suffix80 := by decide +kernel

private theorem ok_root_2_3_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.l T3_2.l T4_3.r T5_2.r suffix80 = some suffix93 := by decide +kernel

private theorem ok_root_2_3_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_2.r T4_3.l T5_2.l suffix93 = some suffix110 := by decide +kernel

private theorem ok_root_2_3_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_2.r T4_3.l T5_2.r suffix110 = some suffix225 := by decide +kernel

private theorem ok_root_2_3_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_2.r T4_3.r T5_2.l suffix225 = some suffix241 := by decide +kernel

private theorem ok_root_2_3_2_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.l suffix242 = some suffix243 := by decide +kernel

private theorem ok_root_2_3_2_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.r suffix243 = some suffix244 := by decide +kernel

private theorem ok_root_2_3_2_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.l suffix244 = some suffix245 := by decide +kernel

private theorem ok_root_2_3_2_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.r suffix245 = some suffix246 := by decide +kernel

private theorem ok_root_2_3_2_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.l suffix246 = some suffix247 := by decide +kernel

private theorem ok_root_2_3_2_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.r suffix247 = some suffix248 := by decide +kernel

private theorem ok_root_2_3_2_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.l suffix248 = some suffix249 := by decide +kernel

private theorem ok_root_2_3_2_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.r suffix249 = some suffix250 := by decide +kernel

private theorem ok_root_2_3_2_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.l suffix250 = some suffix251 := by decide +kernel

private theorem ok_root_2_3_2_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.r suffix251 = some suffix252 := by decide +kernel

private theorem ok_root_2_3_2_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.l suffix252 = some suffix252 := by decide +kernel

private theorem ok_root_2_3_2_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.r suffix252 = some suffix253 := by decide +kernel

private theorem ok_root_2_3_2_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.l suffix253 = some suffix254 := by decide +kernel

private theorem ok_root_2_3_2_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.r suffix254 = some suffix255 := by decide +kernel

private theorem ok_root_2_3_2_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.l suffix255 = some suffix256 := by decide +kernel

private theorem ok_root_2_3_2_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.r suffix256 = some suffix257 := by decide +kernel

private theorem ok_root_2_3_2_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.l suffix257 = some suffix290 := by decide +kernel

private theorem ok_root_2_3_2_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.r suffix290 = some suffix323 := by decide +kernel

private theorem ok_root_2_3_2_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.l suffix323 = some suffix354 := by decide +kernel

private theorem ok_root_2_3_2_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.r suffix354 = some suffix387 := by decide +kernel

private theorem ok_root_2_3_2_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.l suffix387 = some suffix420 := by decide +kernel

private theorem ok_root_2_3_2_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.r suffix420 = some suffix453 := by decide +kernel

private theorem ok_root_2_3_2_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.l suffix453 = some suffix486 := by decide +kernel

private theorem ok_root_2_3_2_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.r suffix486 = some suffix519 := by decide +kernel

private theorem ok_root_2_3_2_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.l suffix519 = some suffix520 := by decide +kernel

private theorem ok_root_2_3_2_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.r suffix520 = some suffix521 := by decide +kernel

private theorem ok_root_2_3_2_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.l suffix521 = some suffix522 := by decide +kernel

private theorem ok_root_2_3_2_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.r suffix522 = some suffix523 := by decide +kernel

private theorem ok_root_2_3_2_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.l suffix523 = some suffix524 := by decide +kernel

private theorem ok_root_2_3_2_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.r suffix524 = some suffix553 := by decide +kernel

private theorem ok_root_2_3_2_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.l suffix553 = some suffix554 := by decide +kernel

private theorem ok_root_2_3_2_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.r suffix554 = some suffix587 := by decide +kernel

private theorem ok_root_2_3_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.l T3_2.r T4_3.r T5_2.r suffix241 = some suffix587 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_0.l T3_2.r T4_3.r T5_2.r suffix242 = some suffix587
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix257)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
            · exact ok_root_2_3_2_b23_b0
            · exact ok_root_2_3_2_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix245)
            · exact ok_root_2_3_2_b23_b2
            · exact ok_root_2_3_2_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix247)
            · exact ok_root_2_3_2_b23_b4
            · exact ok_root_2_3_2_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix249)
            · exact ok_root_2_3_2_b23_b6
            · exact ok_root_2_3_2_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
            · exact ok_root_2_3_2_b23_b8
            · exact ok_root_2_3_2_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix252)
            · exact ok_root_2_3_2_b23_b10
            · exact ok_root_2_3_2_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix254)
            · exact ok_root_2_3_2_b23_b12
            · exact ok_root_2_3_2_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix256)
            · exact ok_root_2_3_2_b23_b14
            · exact ok_root_2_3_2_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix519)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix290)
            · exact ok_root_2_3_2_b23_b16
            · exact ok_root_2_3_2_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix354)
            · exact ok_root_2_3_2_b23_b18
            · exact ok_root_2_3_2_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix420)
            · exact ok_root_2_3_2_b23_b20
            · exact ok_root_2_3_2_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix486)
            · exact ok_root_2_3_2_b23_b22
            · exact ok_root_2_3_2_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix523)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
            · exact ok_root_2_3_2_b23_b24
            · exact ok_root_2_3_2_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
            · exact ok_root_2_3_2_b23_b26
            · exact ok_root_2_3_2_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix524)
            · exact ok_root_2_3_2_b23_b28
            · exact ok_root_2_3_2_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix554)
            · exact ok_root_2_3_2_b23_b30
            · exact ok_root_2_3_2_b23_b31

private theorem ok_root_2_3_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.r T3_2.l T4_3.l T5_2.l suffix587 = some suffix587 := by decide +kernel

private theorem ok_root_2_3_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.r T3_2.l T4_3.l T5_2.r suffix587 = some suffix588 := by decide +kernel

private theorem ok_root_2_3_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.r T3_2.l T4_3.r T5_2.l suffix588 = some suffix588 := by decide +kernel

private theorem ok_root_2_3_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.r T3_2.l T4_3.r T5_2.r suffix588 = some suffix588 := by decide +kernel

private theorem ok_root_2_3_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.r T3_2.r T4_3.l T5_2.l suffix588 = some suffix589 := by decide +kernel

private theorem ok_root_2_3_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.r T3_2.r T4_3.l T5_2.r suffix589 = some suffix590 := by decide +kernel

private theorem ok_root_2_3_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.r T3_2.r T4_3.r T5_2.l suffix590 = some suffix591 := by decide +kernel

private theorem ok_root_2_3_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.r T3_2.r T4_3.r T5_2.r suffix591 = some suffix596 := by decide +kernel

private theorem ok_root_2_3_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_2.v).add T4_3.v).add T5_2.v) T1_6 T2_0 T3_2 T4_3 T5_2 suffix48 = some suffix596 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_0 T3_2 T4_3 T5_2 suffix49 = some suffix596
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix52)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix51)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix50)
            · exact ok_root_2_3_2_b0
            · exact ok_root_2_3_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix51)
            · exact ok_root_2_3_2_b2
            · exact ok_root_2_3_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix54)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix53)
            · exact ok_root_2_3_2_b4
            · exact ok_root_2_3_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix55)
            · exact ok_root_2_3_2_b6
            · exact ok_root_2_3_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
            · exact ok_root_2_3_2_b8
            · exact ok_root_2_3_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
            · exact ok_root_2_3_2_b10
            · exact ok_root_2_3_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
            · exact ok_root_2_3_2_b12
            · exact ok_root_2_3_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
            · exact ok_root_2_3_2_b14
            · exact ok_root_2_3_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix93)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
            · exact ok_root_2_3_2_b16
            · exact ok_root_2_3_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix80)
            · exact ok_root_2_3_2_b18
            · exact ok_root_2_3_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix110)
            · exact ok_root_2_3_2_b20
            · exact ok_root_2_3_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix241)
            · exact ok_root_2_3_2_b22
            · exact ok_root_2_3_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
            · exact ok_root_2_3_2_b24
            · exact ok_root_2_3_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
            · exact ok_root_2_3_2_b26
            · exact ok_root_2_3_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
            · exact ok_root_2_3_2_b28
            · exact ok_root_2_3_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_3_2_b30
            · exact ok_root_2_3_2_b31

private theorem ok_root_2_3_3 : run_root_2_3 T5_3 suffix596 = some suffix747 := by decide +kernel

private theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix747 = some suffix748 := by decide +kernel

private theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix748 = some suffix748 := by decide +kernel

private theorem ok_root_2_3_6 : run_root_2_3 T5_6 suffix748 = some suffix748 := by decide +kernel

private theorem ok_root_2_3_7 : run_root_2_3 T5_7 suffix748 = some suffix748 := by decide +kernel

private theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix748 = some suffix748 := by decide +kernel

private theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix748 = some suffix748 := by decide +kernel

private theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix748 = some suffix748 := by decide +kernel

private theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix748 = some suffix748 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix44 = some suffix748 := by
  have h12 : allH [] run_root_2_3 suffix748 = some suffix748 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_2.v).add T4_4.v).add v.v) T1_6 T2_0 T3_2 T4_4 v

private theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix748 = some suffix748 := by decide +kernel

private theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix748 = some suffix748 := by decide +kernel

private theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix748 = some suffix866 := by decide +kernel

private theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix866 = some suffix1050 := by decide +kernel

private theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix1050 = some suffix1052 := by decide +kernel

private theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix1052 = some suffix1052 := by decide +kernel

private theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix1052 = some suffix1052 := by decide +kernel

private theorem ok_root_2_4_7 : run_root_2_4 T5_7 suffix1052 = some suffix1052 := by decide +kernel

private theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix1052 = some suffix1052 := by decide +kernel

private theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix1052 = some suffix1052 := by decide +kernel

private theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix1052 = some suffix1052 := by decide +kernel

private theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix1052 = some suffix1052 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix748 = some suffix1052 := by
  have h12 : allH [] run_root_2_4 suffix1052 = some suffix1052 := rfl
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

private theorem ok_root_2_5 : run_root_2 T4_5 suffix1052 = some suffix1054 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix1054 = some suffix1054 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix1054 = some suffix1054 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix1054 = some suffix1054 := by decide +kernel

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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_0.v).add T3_3.v).add v.v) T1_6 T2_0 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1056 = some suffix1056 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1056 = some suffix1056 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1056 = some suffix1058 := by decide +kernel

private noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_3.v).add T4_3.v).add v.v) T1_6 T2_0 T3_3 T4_3 v

private theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix1058 = some suffix1059 := by decide +kernel

private theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix1059 = some suffix1062 := by decide +kernel

private theorem ok_root_3_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.l T4_3.l T5_2.l suffix1063 = some suffix1063 := by decide +kernel

private theorem ok_root_3_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.l T4_3.l T5_2.r suffix1063 = some suffix1063 := by decide +kernel

private theorem ok_root_3_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.l T4_3.r T5_2.l suffix1063 = some suffix1064 := by decide +kernel

private theorem ok_root_3_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.l T4_3.r T5_2.r suffix1064 = some suffix1065 := by decide +kernel

private theorem ok_root_3_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.r T4_3.l T5_2.l suffix1065 = some suffix1065 := by decide +kernel

private theorem ok_root_3_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.r T4_3.l T5_2.r suffix1065 = some suffix1065 := by decide +kernel

private theorem ok_root_3_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.r T4_3.r T5_2.l suffix1065 = some suffix1065 := by decide +kernel

private theorem ok_root_3_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.r T4_3.r T5_2.r suffix1065 = some suffix1066 := by decide +kernel

private theorem ok_root_3_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.l T4_3.l T5_2.l suffix1066 = some suffix1066 := by decide +kernel

private theorem ok_root_3_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.l T4_3.l T5_2.r suffix1066 = some suffix1066 := by decide +kernel

private theorem ok_root_3_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.l T4_3.r T5_2.l suffix1066 = some suffix1066 := by decide +kernel

private theorem ok_root_3_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.l T4_3.r T5_2.r suffix1066 = some suffix1066 := by decide +kernel

private theorem ok_root_3_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.r T4_3.l T5_2.l suffix1066 = some suffix1066 := by decide +kernel

private theorem ok_root_3_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.r T4_3.l T5_2.r suffix1066 = some suffix1066 := by decide +kernel

private theorem ok_root_3_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.r T4_3.r T5_2.l suffix1066 = some suffix1066 := by decide +kernel

private theorem ok_root_3_3_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.r T4_3.r T5_2.r suffix1066 = some suffix1066 := by decide +kernel

private theorem ok_root_3_3_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.l T4_3.l T5_2.l suffix1066 = some suffix1067 := by decide +kernel

private theorem ok_root_3_3_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.l T4_3.l T5_2.r suffix1067 = some suffix1077 := by decide +kernel

private theorem ok_root_3_3_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.l T4_3.r T5_2.l suffix1077 = some suffix1092 := by decide +kernel

private theorem ok_root_3_3_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.l suffix1093 = some suffix1094 := by decide +kernel

private theorem ok_root_3_3_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.r suffix1094 = some suffix1095 := by decide +kernel

private theorem ok_root_3_3_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.l suffix1095 = some suffix1096 := by decide +kernel

private theorem ok_root_3_3_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.r suffix1096 = some suffix1097 := by decide +kernel

private theorem ok_root_3_3_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.l suffix1097 = some suffix1098 := by decide +kernel

private theorem ok_root_3_3_2_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.r suffix1098 = some suffix1099 := by decide +kernel

private theorem ok_root_3_3_2_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.l suffix1099 = some suffix1100 := by decide +kernel

private theorem ok_root_3_3_2_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.r suffix1100 = some suffix1101 := by decide +kernel

private theorem ok_root_3_3_2_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.l suffix1101 = some suffix1102 := by decide +kernel

private theorem ok_root_3_3_2_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.r suffix1102 = some suffix1103 := by decide +kernel

private theorem ok_root_3_3_2_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.l suffix1103 = some suffix1104 := by decide +kernel

private theorem ok_root_3_3_2_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.r suffix1104 = some suffix1105 := by decide +kernel

private theorem ok_root_3_3_2_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.l suffix1105 = some suffix1106 := by decide +kernel

private theorem ok_root_3_3_2_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.r suffix1106 = some suffix1107 := by decide +kernel

private theorem ok_root_3_3_2_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.l suffix1107 = some suffix1108 := by decide +kernel

private theorem ok_root_3_3_2_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.r suffix1108 = some suffix1109 := by decide +kernel

private theorem ok_root_3_3_2_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.l suffix1109 = some suffix1142 := by decide +kernel

private theorem ok_root_3_3_2_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.r suffix1142 = some suffix1175 := by decide +kernel

private theorem ok_root_3_3_2_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.l suffix1175 = some suffix1208 := by decide +kernel

private theorem ok_root_3_3_2_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.r suffix1208 = some suffix1241 := by decide +kernel

private theorem ok_root_3_3_2_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.l suffix1241 = some suffix1242 := by decide +kernel

private theorem ok_root_3_3_2_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.r suffix1242 = some suffix1243 := by decide +kernel

private theorem ok_root_3_3_2_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.l suffix1243 = some suffix1244 := by decide +kernel

private theorem ok_root_3_3_2_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.r suffix1244 = some suffix1277 := by decide +kernel

private theorem ok_root_3_3_2_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.l suffix1277 = some suffix1302 := by decide +kernel

private theorem ok_root_3_3_2_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.r suffix1302 = some suffix1331 := by decide +kernel

private theorem ok_root_3_3_2_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.l suffix1331 = some suffix1363 := by decide +kernel

private theorem ok_root_3_3_2_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.r suffix1363 = some suffix1396 := by decide +kernel

private theorem ok_root_3_3_2_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.l suffix1396 = some suffix1397 := by decide +kernel

private theorem ok_root_3_3_2_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.r suffix1397 = some suffix1398 := by decide +kernel

private theorem ok_root_3_3_2_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.l suffix1398 = some suffix1399 := by decide +kernel

private theorem ok_root_3_3_2_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.r suffix1399 = some suffix1431 := by decide +kernel

private theorem ok_root_3_3_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.l T4_3.r T5_2.r suffix1092 = some suffix1431 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_0.l T3_3.l T4_3.r T5_2.r suffix1093 = some suffix1431
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_3_3_2_b19_b0
            · exact ok_root_3_3_2_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1096)
            · exact ok_root_3_3_2_b19_b2
            · exact ok_root_3_3_2_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1098)
            · exact ok_root_3_3_2_b19_b4
            · exact ok_root_3_3_2_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
            · exact ok_root_3_3_2_b19_b6
            · exact ok_root_3_3_2_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
            · exact ok_root_3_3_2_b19_b8
            · exact ok_root_3_3_2_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
            · exact ok_root_3_3_2_b19_b10
            · exact ok_root_3_3_2_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_3_3_2_b19_b12
            · exact ok_root_3_3_2_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
            · exact ok_root_3_3_2_b19_b14
            · exact ok_root_3_3_2_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1241)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_3_3_2_b19_b16
            · exact ok_root_3_3_2_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
            · exact ok_root_3_3_2_b19_b18
            · exact ok_root_3_3_2_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1242)
            · exact ok_root_3_3_2_b19_b20
            · exact ok_root_3_3_2_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
            · exact ok_root_3_3_2_b19_b22
            · exact ok_root_3_3_2_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
            · exact ok_root_3_3_2_b19_b24
            · exact ok_root_3_3_2_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1363)
            · exact ok_root_3_3_2_b19_b26
            · exact ok_root_3_3_2_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1397)
            · exact ok_root_3_3_2_b19_b28
            · exact ok_root_3_3_2_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
            · exact ok_root_3_3_2_b19_b30
            · exact ok_root_3_3_2_b19_b31

private theorem ok_root_3_3_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.r T4_3.l T5_2.l suffix1431 = some suffix1431 := by decide +kernel

private theorem ok_root_3_3_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.r T4_3.l T5_2.r suffix1431 = some suffix1432 := by decide +kernel

private theorem ok_root_3_3_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.r T4_3.r T5_2.l suffix1432 = some suffix1433 := by decide +kernel

private theorem ok_root_3_3_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.r T4_3.r T5_2.r suffix1433 = some suffix1444 := by decide +kernel

private theorem ok_root_3_3_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.r T3_3.l T4_3.l T5_2.l suffix1444 = some suffix1445 := by decide +kernel

private theorem ok_root_3_3_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.r T3_3.l T4_3.l T5_2.r suffix1445 = some suffix1446 := by decide +kernel

private theorem ok_root_3_3_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.r T3_3.l T4_3.r T5_2.l suffix1446 = some suffix1447 := by decide +kernel

private theorem ok_root_3_3_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.r T3_3.l T4_3.r T5_2.r suffix1447 = some suffix1457 := by decide +kernel

private theorem ok_root_3_3_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.r T3_3.r T4_3.l T5_2.l suffix1457 = some suffix1457 := by decide +kernel

private theorem ok_root_3_3_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.r T3_3.r T4_3.l T5_2.r suffix1457 = some suffix1457 := by decide +kernel

private theorem ok_root_3_3_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.r T3_3.r T4_3.r T5_2.l suffix1457 = some suffix1458 := by decide +kernel

private theorem ok_root_3_3_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.r T3_3.r T4_3.r T5_2.r suffix1458 = some suffix1461 := by decide +kernel

private theorem ok_root_3_3_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_3.v).add T4_3.v).add T5_2.v) T1_6 T2_0 T3_3 T4_3 T5_2 suffix1062 = some suffix1461 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_0 T3_3 T4_3 T5_2 suffix1063 = some suffix1461
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
            · exact ok_root_3_3_2_b0
            · exact ok_root_3_3_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
            · exact ok_root_3_3_2_b2
            · exact ok_root_3_3_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_3_3_2_b4
            · exact ok_root_3_3_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_3_3_2_b6
            · exact ok_root_3_3_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
            · exact ok_root_3_3_2_b8
            · exact ok_root_3_3_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
            · exact ok_root_3_3_2_b10
            · exact ok_root_3_3_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
            · exact ok_root_3_3_2_b12
            · exact ok_root_3_3_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
            · exact ok_root_3_3_2_b14
            · exact ok_root_3_3_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1067)
            · exact ok_root_3_3_2_b16
            · exact ok_root_3_3_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
            · exact ok_root_3_3_2_b18
            · exact ok_root_3_3_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
            · exact ok_root_3_3_2_b20
            · exact ok_root_3_3_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1433)
            · exact ok_root_3_3_2_b22
            · exact ok_root_3_3_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1457)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
            · exact ok_root_3_3_2_b24
            · exact ok_root_3_3_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
            · exact ok_root_3_3_2_b26
            · exact ok_root_3_3_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1457)
            · exact ok_root_3_3_2_b28
            · exact ok_root_3_3_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1458)
            · exact ok_root_3_3_2_b30
            · exact ok_root_3_3_2_b31

private theorem ok_root_3_3_3 : run_root_3_3 T5_3 suffix1461 = some suffix1669 := by decide +kernel

private theorem ok_root_3_3_4 : run_root_3_3 T5_4 suffix1669 = some suffix1670 := by decide +kernel

private theorem ok_root_3_3_5 : run_root_3_3 T5_5 suffix1670 = some suffix1670 := by decide +kernel

private theorem ok_root_3_3_6 : run_root_3_3 T5_6 suffix1670 = some suffix1670 := by decide +kernel

private theorem ok_root_3_3_7 : run_root_3_3 T5_7 suffix1670 = some suffix1670 := by decide +kernel

private theorem ok_root_3_3_8 : run_root_3_3 T5_8 suffix1670 = some suffix1670 := by decide +kernel

private theorem ok_root_3_3_9 : run_root_3_3 T5_9 suffix1670 = some suffix1670 := by decide +kernel

private theorem ok_root_3_3_10 : run_root_3_3 T5_10 suffix1670 = some suffix1671 := by decide +kernel

private theorem ok_root_3_3_11 : run_root_3_3 T5_11 suffix1671 = some suffix1672 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix1058 = some suffix1672 := by
  have h12 : allH [] run_root_3_3 suffix1672 = some suffix1672 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_3.v).add T4_4.v).add v.v) T1_6 T2_0 T3_3 T4_4 v

private theorem ok_root_3_4_0 : run_root_3_4 T5_0 suffix1672 = some suffix1672 := by decide +kernel

private theorem ok_root_3_4_1 : run_root_3_4 T5_1 suffix1672 = some suffix1673 := by decide +kernel

private theorem ok_root_3_4_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.l T4_4.l T5_2.l suffix1674 = some suffix1675 := by decide +kernel

private theorem ok_root_3_4_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.l T4_4.l T5_2.r suffix1675 = some suffix1676 := by decide +kernel

private theorem ok_root_3_4_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.l T4_4.r T5_2.l suffix1676 = some suffix1676 := by decide +kernel

private theorem ok_root_3_4_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.l T4_4.r T5_2.r suffix1676 = some suffix1677 := by decide +kernel

private theorem ok_root_3_4_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.r T4_4.l T5_2.l suffix1677 = some suffix1677 := by decide +kernel

private theorem ok_root_3_4_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.r T4_4.l T5_2.r suffix1677 = some suffix1678 := by decide +kernel

private theorem ok_root_3_4_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_3.r T4_4.r T5_2.l suffix1678 = some suffix1678 := by decide +kernel

private theorem ok_root_3_4_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_3.r T4_4.r T5_2.r suffix1678 = some suffix1679 := by decide +kernel

private theorem ok_root_3_4_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.l T4_4.l T5_2.l suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_4_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.l T4_4.l T5_2.r suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_4_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.l T4_4.r T5_2.l suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_4_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.l T4_4.r T5_2.r suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_4_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.r T4_4.l T5_2.l suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_4_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.r T4_4.l T5_2.r suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_4_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_3.r T4_4.r T5_2.l suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_4_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_3.r T4_4.r T5_2.r suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_3_4_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.l T4_4.l T5_2.l suffix1679 = some suffix1680 := by decide +kernel

private theorem ok_root_3_4_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_4.l.l T5_2.r.l suffix1681 = some suffix1682 := by decide +kernel

private theorem ok_root_3_4_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_4.l.l T5_2.r.r suffix1682 = some suffix1715 := by decide +kernel

private theorem ok_root_3_4_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_4.l.r T5_2.r.l suffix1715 = some suffix1716 := by decide +kernel

private theorem ok_root_3_4_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_4.l.r T5_2.r.r suffix1716 = some suffix1717 := by decide +kernel

private theorem ok_root_3_4_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_4.l.l T5_2.r.l suffix1717 = some suffix1718 := by decide +kernel

private theorem ok_root_3_4_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_4.l.l T5_2.r.r suffix1718 = some suffix1719 := by decide +kernel

private theorem ok_root_3_4_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_4.l.r T5_2.r.l suffix1719 = some suffix1720 := by decide +kernel

private theorem ok_root_3_4_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_4.l.r T5_2.r.r suffix1720 = some suffix1721 := by decide +kernel

private theorem ok_root_3_4_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_4.l.l T5_2.r.l suffix1721 = some suffix1722 := by decide +kernel

private theorem ok_root_3_4_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_4.l.l T5_2.r.r suffix1722 = some suffix1723 := by decide +kernel

private theorem ok_root_3_4_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_4.l.r T5_2.r.l suffix1723 = some suffix1723 := by decide +kernel

private theorem ok_root_3_4_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_4.l.r T5_2.r.r suffix1723 = some suffix1724 := by decide +kernel

private theorem ok_root_3_4_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_4.l.l T5_2.r.l suffix1724 = some suffix1725 := by decide +kernel

private theorem ok_root_3_4_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_4.l.l T5_2.r.r suffix1725 = some suffix1726 := by decide +kernel

private theorem ok_root_3_4_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_4.l.r T5_2.r.l suffix1726 = some suffix1727 := by decide +kernel

private theorem ok_root_3_4_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_4.l.r T5_2.r.r suffix1727 = some suffix1728 := by decide +kernel

private theorem ok_root_3_4_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_4.l.l T5_2.r.l suffix1728 = some suffix1761 := by decide +kernel

private theorem ok_root_3_4_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_4.l.l T5_2.r.r suffix1761 = some suffix1794 := by decide +kernel

private theorem ok_root_3_4_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_4.l.r T5_2.r.l suffix1794 = some suffix1795 := by decide +kernel

private theorem ok_root_3_4_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_4.l.r T5_2.r.r suffix1795 = some suffix1828 := by decide +kernel

private theorem ok_root_3_4_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_4.l.l T5_2.r.l suffix1828 = some suffix1829 := by decide +kernel

private theorem ok_root_3_4_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_4.l.l T5_2.r.r suffix1829 = some suffix1862 := by decide +kernel

private theorem ok_root_3_4_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_4.l.r T5_2.r.l suffix1862 = some suffix1863 := by decide +kernel

private theorem ok_root_3_4_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_4.l.r T5_2.r.r suffix1863 = some suffix1896 := by decide +kernel

private theorem ok_root_3_4_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_4.l.l T5_2.r.l suffix1896 = some suffix1897 := by decide +kernel

private theorem ok_root_3_4_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_4.l.l T5_2.r.r suffix1897 = some suffix1930 := by decide +kernel

private theorem ok_root_3_4_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_4.l.r T5_2.r.l suffix1930 = some suffix1931 := by decide +kernel

private theorem ok_root_3_4_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_4.l.r T5_2.r.r suffix1931 = some suffix1960 := by decide +kernel

private theorem ok_root_3_4_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_4.l.l T5_2.r.l suffix1960 = some suffix1961 := by decide +kernel

private theorem ok_root_3_4_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_4.l.l T5_2.r.r suffix1961 = some suffix1994 := by decide +kernel

private theorem ok_root_3_4_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_4.l.r T5_2.r.l suffix1994 = some suffix1995 := by decide +kernel

private theorem ok_root_3_4_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_4.l.r T5_2.r.r suffix1995 = some suffix2028 := by decide +kernel

private theorem ok_root_3_4_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.l T4_4.l T5_2.r suffix1680 = some suffix2028 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_0.l T3_3.l T4_4.l T5_2.r suffix1681 = some suffix2028
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
            · exact ok_root_3_4_2_b17_b0
            · exact ok_root_3_4_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
            · exact ok_root_3_4_2_b17_b2
            · exact ok_root_3_4_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1718)
            · exact ok_root_3_4_2_b17_b4
            · exact ok_root_3_4_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_3_4_2_b17_b6
            · exact ok_root_3_4_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
            · exact ok_root_3_4_2_b17_b8
            · exact ok_root_3_4_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
            · exact ok_root_3_4_2_b17_b10
            · exact ok_root_3_4_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1725)
            · exact ok_root_3_4_2_b17_b12
            · exact ok_root_3_4_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
            · exact ok_root_3_4_2_b17_b14
            · exact ok_root_3_4_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
            · exact ok_root_3_4_2_b17_b16
            · exact ok_root_3_4_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
            · exact ok_root_3_4_2_b17_b18
            · exact ok_root_3_4_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
            · exact ok_root_3_4_2_b17_b20
            · exact ok_root_3_4_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
            · exact ok_root_3_4_2_b17_b22
            · exact ok_root_3_4_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
            · exact ok_root_3_4_2_b17_b24
            · exact ok_root_3_4_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
            · exact ok_root_3_4_2_b17_b26
            · exact ok_root_3_4_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_4_2_b17_b28
            · exact ok_root_3_4_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1995)
            · exact ok_root_3_4_2_b17_b30
            · exact ok_root_3_4_2_b17_b31

private theorem ok_root_3_4_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.l T4_4.r T5_2.l suffix2028 = some suffix2028 := by decide +kernel

private theorem ok_root_3_4_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.l T4_4.r T5_2.r suffix2028 = some suffix2041 := by decide +kernel

private theorem ok_root_3_4_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.r T4_4.l T5_2.l suffix2041 = some suffix2042 := by decide +kernel

private theorem ok_root_3_4_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.r T4_4.l T5_2.r suffix2042 = some suffix2149 := by decide +kernel

private theorem ok_root_3_4_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_3.r T4_4.r T5_2.l suffix2149 = some suffix2149 := by decide +kernel

private theorem ok_root_3_4_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_0.l T3_3.r T4_4.r T5_2.r suffix2149 = some suffix2171 := by decide +kernel

private theorem ok_root_3_4_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_0.r T3_3.l T4_4.l T5_2.l suffix2171 = some suffix2172 := by decide +kernel

private theorem ok_root_3_4_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_0.r T3_3.l T4_4.l T5_2.r suffix2172 = some suffix2209 := by decide +kernel

private theorem ok_root_3_4_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_0.r T3_3.l T4_4.r T5_2.l suffix2209 = some suffix2209 := by decide +kernel

private theorem ok_root_3_4_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_0.r T3_3.l T4_4.r T5_2.r suffix2209 = some suffix2211 := by decide +kernel

private theorem ok_root_3_4_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_0.r T3_3.r T4_4.l T5_2.l suffix2211 = some suffix2212 := by decide +kernel

private theorem ok_root_3_4_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_0.r T3_3.r T4_4.l T5_2.r suffix2212 = some suffix2243 := by decide +kernel

private theorem ok_root_3_4_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_0.r T3_3.r T4_4.r T5_2.l suffix2243 = some suffix2243 := by decide +kernel

private theorem ok_root_3_4_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_0.r T3_3.r T4_4.r T5_2.r suffix2243 = some suffix2246 := by decide +kernel

private theorem ok_root_3_4_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_3.v).add T4_4.v).add T5_2.v) T1_6 T2_0 T3_3 T4_4 T5_2 suffix1673 = some suffix2246 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_0 T3_3 T4_4 T5_2 suffix1674 = some suffix2246
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1675)
            · exact ok_root_3_4_2_b0
            · exact ok_root_3_4_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1676)
            · exact ok_root_3_4_2_b2
            · exact ok_root_3_4_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
            · exact ok_root_3_4_2_b4
            · exact ok_root_3_4_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
            · exact ok_root_3_4_2_b6
            · exact ok_root_3_4_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
            · exact ok_root_3_4_2_b8
            · exact ok_root_3_4_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
            · exact ok_root_3_4_2_b10
            · exact ok_root_3_4_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
            · exact ok_root_3_4_2_b12
            · exact ok_root_3_4_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
            · exact ok_root_3_4_2_b14
            · exact ok_root_3_4_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
            · exact ok_root_3_4_2_b16
            · exact ok_root_3_4_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2028)
            · exact ok_root_3_4_2_b18
            · exact ok_root_3_4_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
            · exact ok_root_3_4_2_b20
            · exact ok_root_3_4_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2149)
            · exact ok_root_3_4_2_b22
            · exact ok_root_3_4_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2172)
            · exact ok_root_3_4_2_b24
            · exact ok_root_3_4_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2209)
            · exact ok_root_3_4_2_b26
            · exact ok_root_3_4_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2212)
            · exact ok_root_3_4_2_b28
            · exact ok_root_3_4_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2243)
            · exact ok_root_3_4_2_b30
            · exact ok_root_3_4_2_b31

private theorem ok_root_3_4_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_0.l T3_3.l T4_4.l T5_3.l suffix2247 = some suffix2248 := by decide +kernel

private theorem ok_root_3_4_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_0.l T3_3.l T4_4.l T5_3.r suffix2248 = some suffix2249 := by decide +kernel

private theorem ok_root_3_4_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_0.l T3_3.l T4_4.r T5_3.l suffix2249 = some suffix2250 := by decide +kernel

private theorem ok_root_3_4_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_0.l T3_3.l T4_4.r T5_3.r suffix2250 = some suffix2251 := by decide +kernel

private theorem ok_root_3_4_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_0.l T3_3.r T4_4.l T5_3.l suffix2251 = some suffix2252 := by decide +kernel

private theorem ok_root_3_4_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_0.l T3_3.r T4_4.l T5_3.r suffix2252 = some suffix2253 := by decide +kernel

private theorem ok_root_3_4_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_0.l T3_3.r T4_4.r T5_3.l suffix2253 = some suffix2254 := by decide +kernel

private theorem ok_root_3_4_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_0.l T3_3.r T4_4.r T5_3.r suffix2254 = some suffix2255 := by decide +kernel

private theorem ok_root_3_4_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_0.r T3_3.l T4_4.l T5_3.l suffix2255 = some suffix2256 := by decide +kernel

private theorem ok_root_3_4_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_0.r T3_3.l T4_4.l T5_3.r suffix2256 = some suffix2256 := by decide +kernel

private theorem ok_root_3_4_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_0.r T3_3.l T4_4.r T5_3.l suffix2256 = some suffix2256 := by decide +kernel

private theorem ok_root_3_4_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_0.r T3_3.l T4_4.r T5_3.r suffix2256 = some suffix2256 := by decide +kernel

private theorem ok_root_3_4_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_0.r T3_3.r T4_4.l T5_3.l suffix2256 = some suffix2256 := by decide +kernel

private theorem ok_root_3_4_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_0.r T3_3.r T4_4.l T5_3.r suffix2256 = some suffix2256 := by decide +kernel

private theorem ok_root_3_4_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_0.r T3_3.r T4_4.r T5_3.l suffix2256 = some suffix2257 := by decide +kernel

private theorem ok_root_3_4_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_0.r T3_3.r T4_4.r T5_3.r suffix2257 = some suffix2258 := by decide +kernel

private theorem ok_root_3_4_3_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_4.l.l T5_3.l.l suffix2259 = some suffix2292 := by decide +kernel

private theorem ok_root_3_4_3_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_4.l.l T5_3.l.r suffix2292 = some suffix2323 := by decide +kernel

private theorem ok_root_3_4_3_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_4.l.r T5_3.l.l suffix2323 = some suffix2356 := by decide +kernel

private theorem ok_root_3_4_3_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_4.l.r T5_3.l.r suffix2356 = some suffix2387 := by decide +kernel

private theorem ok_root_3_4_3_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_4.l.l T5_3.l.l suffix2387 = some suffix2420 := by decide +kernel

private theorem ok_root_3_4_3_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_4.l.l T5_3.l.r suffix2420 = some suffix2421 := by decide +kernel

private theorem ok_root_3_4_3_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_4.l.r T5_3.l.l suffix2421 = some suffix2454 := by decide +kernel

private theorem ok_root_3_4_3_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_4.l.r T5_3.l.r suffix2454 = some suffix2487 := by decide +kernel

private theorem ok_root_3_4_3_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_4.l.l T5_3.l.l suffix2487 = some suffix2488 := by decide +kernel

private theorem ok_root_3_4_3_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_4.l.l T5_3.l.r suffix2488 = some suffix2489 := by decide +kernel

private theorem ok_root_3_4_3_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_4.l.r T5_3.l.l suffix2489 = some suffix2490 := by decide +kernel

private theorem ok_root_3_4_3_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_4.l.r T5_3.l.r suffix2490 = some suffix2491 := by decide +kernel

private theorem ok_root_3_4_3_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_4.l.l T5_3.l.l suffix2491 = some suffix2492 := by decide +kernel

private theorem ok_root_3_4_3_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_4.l.l T5_3.l.r suffix2492 = some suffix2493 := by decide +kernel

private theorem ok_root_3_4_3_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_4.l.r T5_3.l.l suffix2493 = some suffix2494 := by decide +kernel

private theorem ok_root_3_4_3_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_4.l.r T5_3.l.r suffix2494 = some suffix2495 := by decide +kernel

private theorem ok_root_3_4_3_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_4.l.l T5_3.l.l suffix2495 = some suffix2528 := by decide +kernel

private theorem ok_root_3_4_3_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_4.l.l T5_3.l.r suffix2528 = some suffix2561 := by decide +kernel

private theorem ok_root_3_4_3_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_4.l.r T5_3.l.l suffix2561 = some suffix2594 := by decide +kernel

private theorem ok_root_3_4_3_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_4.l.r T5_3.l.r suffix2594 = some suffix2627 := by decide +kernel

private theorem ok_root_3_4_3_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_4.l.l T5_3.l.l suffix2627 = some suffix2660 := by decide +kernel

private theorem ok_root_3_4_3_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_4.l.l T5_3.l.r suffix2660 = some suffix2693 := by decide +kernel

private theorem ok_root_3_4_3_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_4.l.r T5_3.l.l suffix2693 = some suffix2726 := by decide +kernel

private theorem ok_root_3_4_3_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_4.l.r T5_3.l.r suffix2726 = some suffix2759 := by decide +kernel

private theorem ok_root_3_4_3_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_4.l.l T5_3.l.l suffix2759 = some suffix2792 := by decide +kernel

private theorem ok_root_3_4_3_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_4.l.l T5_3.l.r suffix2792 = some suffix2793 := by decide +kernel

private theorem ok_root_3_4_3_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_4.l.r T5_3.l.l suffix2793 = some suffix2826 := by decide +kernel

private theorem ok_root_3_4_3_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_4.l.r T5_3.l.r suffix2826 = some suffix2859 := by decide +kernel

private theorem ok_root_3_4_3_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_4.l.l T5_3.l.l suffix2859 = some suffix2892 := by decide +kernel

private theorem ok_root_3_4_3_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_4.l.l T5_3.l.r suffix2892 = some suffix2924 := by decide +kernel

private theorem ok_root_3_4_3_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_4.l.r T5_3.l.l suffix2924 = some suffix2957 := by decide +kernel

private theorem ok_root_3_4_3_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_4.l.r T5_3.l.r suffix2957 = some suffix2990 := by decide +kernel

private theorem ok_root_3_4_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_0.l T3_3.l T4_4.l T5_3.l suffix2258 = some suffix2990 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_0.l T3_3.l T4_4.l T5_3.l suffix2259 = some suffix2990
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2487)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
            · exact ok_root_3_4_3_b16_b0
            · exact ok_root_3_4_3_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2356)
            · exact ok_root_3_4_3_b16_b2
            · exact ok_root_3_4_3_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2420)
            · exact ok_root_3_4_3_b16_b4
            · exact ok_root_3_4_3_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2454)
            · exact ok_root_3_4_3_b16_b6
            · exact ok_root_3_4_3_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
            · exact ok_root_3_4_3_b16_b8
            · exact ok_root_3_4_3_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2490)
            · exact ok_root_3_4_3_b16_b10
            · exact ok_root_3_4_3_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2492)
            · exact ok_root_3_4_3_b16_b12
            · exact ok_root_3_4_3_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2494)
            · exact ok_root_3_4_3_b16_b14
            · exact ok_root_3_4_3_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2528)
            · exact ok_root_3_4_3_b16_b16
            · exact ok_root_3_4_3_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2594)
            · exact ok_root_3_4_3_b16_b18
            · exact ok_root_3_4_3_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_3_4_3_b16_b20
            · exact ok_root_3_4_3_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_3_4_3_b16_b22
            · exact ok_root_3_4_3_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2792)
            · exact ok_root_3_4_3_b16_b24
            · exact ok_root_3_4_3_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2826)
            · exact ok_root_3_4_3_b16_b26
            · exact ok_root_3_4_3_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2892)
            · exact ok_root_3_4_3_b16_b28
            · exact ok_root_3_4_3_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
            · exact ok_root_3_4_3_b16_b30
            · exact ok_root_3_4_3_b16_b31

private theorem ok_root_3_4_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_0.l T3_3.l T4_4.l T5_3.r suffix2990 = some suffix3078 := by decide +kernel

private theorem ok_root_3_4_3_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_4.r.l T5_3.l.l suffix3079 = some suffix3096 := by decide +kernel

private theorem ok_root_3_4_3_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_4.r.l T5_3.l.r suffix3096 = some suffix3115 := by decide +kernel

private theorem ok_root_3_4_3_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_4.r.r T5_3.l.l suffix3115 = some suffix3116 := by decide +kernel

private theorem ok_root_3_4_3_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.l T3_3.l.l T4_4.r.r T5_3.l.r suffix3116 = some suffix3117 := by decide +kernel

private theorem ok_root_3_4_3_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_4.r.l T5_3.l.l suffix3117 = some suffix3140 := by decide +kernel

private theorem ok_root_3_4_3_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_4.r.l T5_3.l.r suffix3140 = some suffix3141 := by decide +kernel

private theorem ok_root_3_4_3_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_4.r.r T5_3.l.l suffix3141 = some suffix3142 := by decide +kernel

private theorem ok_root_3_4_3_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.l T3_3.l.r T4_4.r.r T5_3.l.r suffix3142 = some suffix3143 := by decide +kernel

private theorem ok_root_3_4_3_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_4.r.l T5_3.l.l suffix3143 = some suffix3144 := by decide +kernel

private theorem ok_root_3_4_3_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_4.r.l T5_3.l.r suffix3144 = some suffix3145 := by decide +kernel

private theorem ok_root_3_4_3_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_4.r.r T5_3.l.l suffix3145 = some suffix3145 := by decide +kernel

private theorem ok_root_3_4_3_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.r T3_3.l.l T4_4.r.r T5_3.l.r suffix3145 = some suffix3145 := by decide +kernel

private theorem ok_root_3_4_3_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_4.r.l T5_3.l.l suffix3145 = some suffix3146 := by decide +kernel

private theorem ok_root_3_4_3_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_4.r.l T5_3.l.r suffix3146 = some suffix3147 := by decide +kernel

private theorem ok_root_3_4_3_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_4.r.r T5_3.l.l suffix3147 = some suffix3148 := by decide +kernel

private theorem ok_root_3_4_3_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.r T3_3.l.r T4_4.r.r T5_3.l.r suffix3148 = some suffix3149 := by decide +kernel

private theorem ok_root_3_4_3_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_4.r.l T5_3.l.l suffix3149 = some suffix3181 := by decide +kernel

private theorem ok_root_3_4_3_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_4.r.l T5_3.l.r suffix3181 = some suffix3214 := by decide +kernel

private theorem ok_root_3_4_3_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_4.r.r T5_3.l.l suffix3214 = some suffix3215 := by decide +kernel

private theorem ok_root_3_4_3_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.l T3_3.l.l T4_4.r.r T5_3.l.r suffix3215 = some suffix3216 := by decide +kernel

private theorem ok_root_3_4_3_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_4.r.l T5_3.l.l suffix3216 = some suffix3249 := by decide +kernel

private theorem ok_root_3_4_3_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_4.r.l T5_3.l.r suffix3249 = some suffix3282 := by decide +kernel

private theorem ok_root_3_4_3_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_4.r.r T5_3.l.l suffix3282 = some suffix3283 := by decide +kernel

private theorem ok_root_3_4_3_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.l T3_3.l.r T4_4.r.r T5_3.l.r suffix3283 = some suffix3303 := by decide +kernel

private theorem ok_root_3_4_3_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_4.r.l T5_3.l.l suffix3303 = some suffix3304 := by decide +kernel

private theorem ok_root_3_4_3_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_4.r.l T5_3.l.r suffix3304 = some suffix3305 := by decide +kernel

private theorem ok_root_3_4_3_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_4.r.r T5_3.l.l suffix3305 = some suffix3306 := by decide +kernel

private theorem ok_root_3_4_3_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.r T3_3.l.l T4_4.r.r T5_3.l.r suffix3306 = some suffix3307 := by decide +kernel

private theorem ok_root_3_4_3_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_4.r.l T5_3.l.l suffix3307 = some suffix3339 := by decide +kernel

private theorem ok_root_3_4_3_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_4.r.l T5_3.l.r suffix3339 = some suffix3372 := by decide +kernel

private theorem ok_root_3_4_3_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_4.r.r T5_3.l.l suffix3372 = some suffix3373 := by decide +kernel

private theorem ok_root_3_4_3_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.r T3_3.l.r T4_4.r.r T5_3.l.r suffix3373 = some suffix3390 := by decide +kernel

private theorem ok_root_3_4_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_0.l T3_3.l T4_4.r T5_3.l suffix3078 = some suffix3390 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_0.l T3_3.l T4_4.r T5_3.l suffix3079 = some suffix3390
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3143)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3096)
            · exact ok_root_3_4_3_b18_b0
            · exact ok_root_3_4_3_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3116)
            · exact ok_root_3_4_3_b18_b2
            · exact ok_root_3_4_3_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3140)
            · exact ok_root_3_4_3_b18_b4
            · exact ok_root_3_4_3_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3142)
            · exact ok_root_3_4_3_b18_b6
            · exact ok_root_3_4_3_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3144)
            · exact ok_root_3_4_3_b18_b8
            · exact ok_root_3_4_3_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3145)
            · exact ok_root_3_4_3_b18_b10
            · exact ok_root_3_4_3_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3146)
            · exact ok_root_3_4_3_b18_b12
            · exact ok_root_3_4_3_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
            · exact ok_root_3_4_3_b18_b14
            · exact ok_root_3_4_3_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3303)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3181)
            · exact ok_root_3_4_3_b18_b16
            · exact ok_root_3_4_3_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3215)
            · exact ok_root_3_4_3_b18_b18
            · exact ok_root_3_4_3_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3249)
            · exact ok_root_3_4_3_b18_b20
            · exact ok_root_3_4_3_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3283)
            · exact ok_root_3_4_3_b18_b22
            · exact ok_root_3_4_3_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3307)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
            · exact ok_root_3_4_3_b18_b24
            · exact ok_root_3_4_3_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3306)
            · exact ok_root_3_4_3_b18_b26
            · exact ok_root_3_4_3_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3339)
            · exact ok_root_3_4_3_b18_b28
            · exact ok_root_3_4_3_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
            · exact ok_root_3_4_3_b18_b30
            · exact ok_root_3_4_3_b18_b31

private theorem ok_root_3_4_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_0.l T3_3.l T4_4.r T5_3.r suffix3390 = some suffix3473 := by decide +kernel

private theorem ok_root_3_4_3_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.l T3_3.r.l T4_4.l.l T5_3.l.l suffix3474 = some suffix3475 := by decide +kernel

private theorem ok_root_3_4_3_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.l T3_3.r.l T4_4.l.l T5_3.l.r suffix3475 = some suffix3476 := by decide +kernel

private theorem ok_root_3_4_3_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.l T3_3.r.l T4_4.l.r T5_3.l.l suffix3476 = some suffix3477 := by decide +kernel

private theorem ok_root_3_4_3_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.l T3_3.r.l T4_4.l.r T5_3.l.r suffix3477 = some suffix3478 := by decide +kernel

private theorem ok_root_3_4_3_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.l T3_3.r.r T4_4.l.l T5_3.l.l suffix3478 = some suffix3479 := by decide +kernel

private theorem ok_root_3_4_3_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.l T3_3.r.r T4_4.l.l T5_3.l.r suffix3479 = some suffix3479 := by decide +kernel

private theorem ok_root_3_4_3_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.l T3_3.r.r T4_4.l.r T5_3.l.l suffix3479 = some suffix3480 := by decide +kernel

private theorem ok_root_3_4_3_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.l T3_3.r.r T4_4.l.r T5_3.l.r suffix3480 = some suffix3481 := by decide +kernel

private theorem ok_root_3_4_3_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.r T3_3.r.l T4_4.l.l T5_3.l.l suffix3481 = some suffix3482 := by decide +kernel

private theorem ok_root_3_4_3_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.r T3_3.r.l T4_4.l.l T5_3.l.r suffix3482 = some suffix3483 := by decide +kernel

private theorem ok_root_3_4_3_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.r T3_3.r.l T4_4.l.r T5_3.l.l suffix3483 = some suffix3484 := by decide +kernel

private theorem ok_root_3_4_3_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.r T3_3.r.l T4_4.l.r T5_3.l.r suffix3484 = some suffix3485 := by decide +kernel

private theorem ok_root_3_4_3_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.r T3_3.r.r T4_4.l.l T5_3.l.l suffix3485 = some suffix3485 := by decide +kernel

private theorem ok_root_3_4_3_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.r T3_3.r.r T4_4.l.l T5_3.l.r suffix3485 = some suffix3485 := by decide +kernel

private theorem ok_root_3_4_3_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_0.l.r T3_3.r.r T4_4.l.r T5_3.l.l suffix3485 = some suffix3486 := by decide +kernel

private theorem ok_root_3_4_3_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_0.l.r T3_3.r.r T4_4.l.r T5_3.l.r suffix3486 = some suffix3487 := by decide +kernel

private theorem ok_root_3_4_3_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.l T3_3.r.l T4_4.l.l T5_3.l.l suffix3487 = some suffix3520 := by decide +kernel

private theorem ok_root_3_4_3_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.l T3_3.r.l T4_4.l.l T5_3.l.r suffix3520 = some suffix3538 := by decide +kernel

private theorem ok_root_3_4_3_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.l T3_3.r.l T4_4.l.r T5_3.l.l suffix3538 = some suffix3571 := by decide +kernel

private theorem ok_root_3_4_3_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.l T3_3.r.l T4_4.l.r T5_3.l.r suffix3571 = some suffix3603 := by decide +kernel

private theorem ok_root_3_4_3_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.l T3_3.r.r T4_4.l.l T5_3.l.l suffix3603 = some suffix3604 := by decide +kernel

private theorem ok_root_3_4_3_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.l T3_3.r.r T4_4.l.l T5_3.l.r suffix3604 = some suffix3605 := by decide +kernel

private theorem ok_root_3_4_3_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.l T3_3.r.r T4_4.l.r T5_3.l.l suffix3605 = some suffix3606 := by decide +kernel

private theorem ok_root_3_4_3_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.l T3_3.r.r T4_4.l.r T5_3.l.r suffix3606 = some suffix3607 := by decide +kernel

private theorem ok_root_3_4_3_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.r T3_3.r.l T4_4.l.l T5_3.l.l suffix3607 = some suffix3638 := by decide +kernel

private theorem ok_root_3_4_3_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.r T3_3.r.l T4_4.l.l T5_3.l.r suffix3638 = some suffix3661 := by decide +kernel

private theorem ok_root_3_4_3_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.r T3_3.r.l T4_4.l.r T5_3.l.l suffix3661 = some suffix3694 := by decide +kernel

private theorem ok_root_3_4_3_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.r T3_3.r.l T4_4.l.r T5_3.l.r suffix3694 = some suffix3727 := by decide +kernel

private theorem ok_root_3_4_3_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.r T3_3.r.r T4_4.l.l T5_3.l.l suffix3727 = some suffix3728 := by decide +kernel

private theorem ok_root_3_4_3_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.r T3_3.r.r T4_4.l.l T5_3.l.r suffix3728 = some suffix3729 := by decide +kernel

private theorem ok_root_3_4_3_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_0.l.r T3_3.r.r T4_4.l.r T5_3.l.l suffix3729 = some suffix3730 := by decide +kernel

private theorem ok_root_3_4_3_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_0.l.r T3_3.r.r T4_4.l.r T5_3.l.r suffix3730 = some suffix3746 := by decide +kernel

private theorem ok_root_3_4_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_0.l T3_3.r T4_4.l T5_3.l suffix3473 = some suffix3746 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_0.l T3_3.r T4_4.l T5_3.l suffix3474 = some suffix3746
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3487)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3481)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3475)
            · exact ok_root_3_4_3_b20_b0
            · exact ok_root_3_4_3_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
            · exact ok_root_3_4_3_b20_b2
            · exact ok_root_3_4_3_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3479)
            · exact ok_root_3_4_3_b20_b4
            · exact ok_root_3_4_3_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3480)
            · exact ok_root_3_4_3_b20_b6
            · exact ok_root_3_4_3_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3485)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3482)
            · exact ok_root_3_4_3_b20_b8
            · exact ok_root_3_4_3_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3484)
            · exact ok_root_3_4_3_b20_b10
            · exact ok_root_3_4_3_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3485)
            · exact ok_root_3_4_3_b20_b12
            · exact ok_root_3_4_3_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
            · exact ok_root_3_4_3_b20_b14
            · exact ok_root_3_4_3_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3607)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3520)
            · exact ok_root_3_4_3_b20_b16
            · exact ok_root_3_4_3_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3571)
            · exact ok_root_3_4_3_b20_b18
            · exact ok_root_3_4_3_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3604)
            · exact ok_root_3_4_3_b20_b20
            · exact ok_root_3_4_3_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3606)
            · exact ok_root_3_4_3_b20_b22
            · exact ok_root_3_4_3_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3638)
            · exact ok_root_3_4_3_b20_b24
            · exact ok_root_3_4_3_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3694)
            · exact ok_root_3_4_3_b20_b26
            · exact ok_root_3_4_3_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
            · exact ok_root_3_4_3_b20_b28
            · exact ok_root_3_4_3_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3730)
            · exact ok_root_3_4_3_b20_b30
            · exact ok_root_3_4_3_b20_b31

private theorem ok_root_3_4_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_0.l T3_3.r T4_4.l T5_3.r suffix3746 = some suffix3757 := by decide +kernel

private theorem ok_root_3_4_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_0.l T3_3.r T4_4.r T5_3.l suffix3757 = some suffix3936 := by decide +kernel

private theorem ok_root_3_4_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_0.l T3_3.r T4_4.r T5_3.r suffix3936 = some suffix4031 := by decide +kernel

private theorem ok_root_3_4_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_0.r T3_3.l T4_4.l T5_3.l suffix4031 = some suffix4099 := by decide +kernel

private theorem ok_root_3_4_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_0.r T3_3.l T4_4.l T5_3.r suffix4099 = some suffix4100 := by decide +kernel

private theorem ok_root_3_4_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_0.r T3_3.l T4_4.r T5_3.l suffix4100 = some suffix4111 := by decide +kernel

private theorem ok_root_3_4_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_0.r T3_3.l T4_4.r T5_3.r suffix4111 = some suffix4112 := by decide +kernel

private theorem ok_root_3_4_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_0.r T3_3.r T4_4.l T5_3.l suffix4112 = some suffix4167 := by decide +kernel

private theorem ok_root_3_4_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_0.r T3_3.r T4_4.l T5_3.r suffix4167 = some suffix4171 := by decide +kernel

private theorem ok_root_3_4_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_0.r T3_3.r T4_4.r T5_3.l suffix4171 = some suffix4210 := by decide +kernel

private theorem ok_root_3_4_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_0.r T3_3.r T4_4.r T5_3.r suffix4210 = some suffix4211 := by decide +kernel

private theorem ok_root_3_4_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_3.v).add T4_4.v).add T5_3.v) T1_6 T2_0 T3_3 T4_4 T5_3 suffix2246 = some suffix4211 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_0 T3_3 T4_4 T5_3 suffix2247 = some suffix4211
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2255)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2248)
            · exact ok_root_3_4_3_b0
            · exact ok_root_3_4_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2250)
            · exact ok_root_3_4_3_b2
            · exact ok_root_3_4_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
            · exact ok_root_3_4_3_b4
            · exact ok_root_3_4_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
            · exact ok_root_3_4_3_b6
            · exact ok_root_3_4_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_3_4_3_b8
            · exact ok_root_3_4_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_3_4_3_b10
            · exact ok_root_3_4_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_3_4_3_b12
            · exact ok_root_3_4_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
            · exact ok_root_3_4_3_b14
            · exact ok_root_3_4_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4031)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2990)
            · exact ok_root_3_4_3_b16
            · exact ok_root_3_4_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3390)
            · exact ok_root_3_4_3_b18
            · exact ok_root_3_4_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
            · exact ok_root_3_4_3_b20
            · exact ok_root_3_4_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3936)
            · exact ok_root_3_4_3_b22
            · exact ok_root_3_4_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4112)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4099)
            · exact ok_root_3_4_3_b24
            · exact ok_root_3_4_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4111)
            · exact ok_root_3_4_3_b26
            · exact ok_root_3_4_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4167)
            · exact ok_root_3_4_3_b28
            · exact ok_root_3_4_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4210)
            · exact ok_root_3_4_3_b30
            · exact ok_root_3_4_3_b31

private theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix4211 = some suffix4218 := by decide +kernel

private theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix4218 = some suffix4218 := by decide +kernel

private theorem ok_root_3_4_6 : run_root_3_4 T5_6 suffix4218 = some suffix4218 := by decide +kernel

private theorem ok_root_3_4_7 : run_root_3_4 T5_7 suffix4218 = some suffix4218 := by decide +kernel

private theorem ok_root_3_4_8 : run_root_3_4 T5_8 suffix4218 = some suffix4218 := by decide +kernel

private theorem ok_root_3_4_9 : run_root_3_4 T5_9 suffix4218 = some suffix4218 := by decide +kernel

private theorem ok_root_3_4_10 : run_root_3_4 T5_10 suffix4218 = some suffix4218 := by decide +kernel

private theorem ok_root_3_4_11 : run_root_3_4 T5_11 suffix4218 = some suffix4218 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix1672 = some suffix4218 := by
  have h12 : allH [] run_root_3_4 suffix4218 = some suffix4218 := rfl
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

private theorem ok_root_3_5 : run_root_3 T4_5 suffix4218 = some suffix4247 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix4247 = some suffix4247 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix4247 = some suffix4247 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix4247 = some suffix4247 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix4247 = some suffix4247 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix4247 = some suffix4247 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix4247 = some suffix4247 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1056 = some suffix4247 := by
  have h12 : allH [] run_root_3 suffix4247 = some suffix4247 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix4247 = some suffix4292 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix4292 = some suffix4297 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4297 = some suffix4298 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4298 = some suffix4302 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4302 = some suffix4318 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4318 = some suffix4350 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4350 = some suffix4365 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4365 = some suffix4375 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_0.v) T1_6 T2_0 L3 L4 L5 suffix0 = some suffix4375 := by
  have h12 : allH [] run_root suffix4375 = some suffix4375 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_0 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_00

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_6_0 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_0 L3 L4 L5 hs_6_0 = true := by
  rw [Replay06_00.original]
  exact Replay06_00.checked
#print axioms sub2_6_0
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_6_0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
