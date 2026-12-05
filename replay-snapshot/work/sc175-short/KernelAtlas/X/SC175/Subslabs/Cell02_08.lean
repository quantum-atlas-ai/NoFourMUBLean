import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell02_08
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_8.v).add v.v) T1_2 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix5 = some suffix16 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_8.v).add T3_2.v).add v.v) T1_2 T2_8 T3_2 v L5

private noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_2.v).add T4_0.v).add v.v) T1_2 T2_8 T3_2 T4_0 v

private theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix16 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_7 : run_root_2_0 T5_7 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_10 : run_root_2_0 T5_10 suffix17 = some suffix139 := by decide +kernel

private theorem ok_root_2_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.l T3_2.l T4_0.l T5_11.l suffix140 = some suffix140 := by decide +kernel

private theorem ok_root_2_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.l T3_2.l T4_0.l T5_11.r suffix140 = some suffix140 := by decide +kernel

private theorem ok_root_2_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.l T3_2.l T4_0.r T5_11.l suffix140 = some suffix140 := by decide +kernel

private theorem ok_root_2_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.l T3_2.l T4_0.r T5_11.r suffix140 = some suffix140 := by decide +kernel

private theorem ok_root_2_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.l T3_2.r T4_0.l T5_11.l suffix140 = some suffix146 := by decide +kernel

private theorem ok_root_2_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.l T3_2.r T4_0.l T5_11.r suffix146 = some suffix147 := by decide +kernel

private theorem ok_root_2_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.l T3_2.r T4_0.r T5_11.l suffix147 = some suffix148 := by decide +kernel

private theorem ok_root_2_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.l T3_2.r T4_0.r T5_11.r suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_2_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.r T3_2.l T4_0.l T5_11.l suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_2_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.r T3_2.l T4_0.l T5_11.r suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_2_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.r T3_2.l T4_0.r T5_11.l suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_2_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.r T3_2.l T4_0.r T5_11.r suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_2_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.r T3_2.r T4_0.l T5_11.l suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_2_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.r T3_2.r T4_0.l T5_11.r suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_2_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.r T3_2.r T4_0.r T5_11.l suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_2_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.r T3_2.r T4_0.r T5_11.r suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_2_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.l T3_2.l T4_0.l T5_11.l suffix148 = some suffix152 := by decide +kernel

private theorem ok_root_2_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.l T3_2.l T4_0.l T5_11.r suffix152 = some suffix153 := by decide +kernel

private theorem ok_root_2_0_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.l T3_2.l T4_0.r T5_11.l suffix153 = some suffix153 := by decide +kernel

private theorem ok_root_2_0_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.l T3_2.l T4_0.r T5_11.r suffix153 = some suffix153 := by decide +kernel

private theorem ok_root_2_0_11_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.l suffix154 = some suffix155 := by decide +kernel

private theorem ok_root_2_0_11_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.r suffix155 = some suffix156 := by decide +kernel

private theorem ok_root_2_0_11_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.l suffix156 = some suffix157 := by decide +kernel

private theorem ok_root_2_0_11_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.r suffix157 = some suffix158 := by decide +kernel

private theorem ok_root_2_0_11_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.l suffix158 = some suffix191 := by decide +kernel

private theorem ok_root_2_0_11_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.r suffix191 = some suffix214 := by decide +kernel

private theorem ok_root_2_0_11_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.l suffix214 = some suffix215 := by decide +kernel

private theorem ok_root_2_0_11_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.r suffix215 = some suffix235 := by decide +kernel

private theorem ok_root_2_0_11_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.l suffix235 = some suffix235 := by decide +kernel

private theorem ok_root_2_0_11_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.r suffix235 = some suffix235 := by decide +kernel

private theorem ok_root_2_0_11_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.l suffix235 = some suffix235 := by decide +kernel

private theorem ok_root_2_0_11_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.r suffix235 = some suffix235 := by decide +kernel

private theorem ok_root_2_0_11_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.l suffix235 = some suffix236 := by decide +kernel

private theorem ok_root_2_0_11_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.r suffix236 = some suffix237 := by decide +kernel

private theorem ok_root_2_0_11_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.l suffix237 = some suffix238 := by decide +kernel

private theorem ok_root_2_0_11_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.r suffix238 = some suffix239 := by decide +kernel

private theorem ok_root_2_0_11_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.l suffix239 = some suffix270 := by decide +kernel

private theorem ok_root_2_0_11_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.r suffix270 = some suffix271 := by decide +kernel

private theorem ok_root_2_0_11_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.l suffix271 = some suffix272 := by decide +kernel

private theorem ok_root_2_0_11_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.r suffix272 = some suffix273 := by decide +kernel

private theorem ok_root_2_0_11_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.l suffix273 = some suffix306 := by decide +kernel

private theorem ok_root_2_0_11_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.r suffix306 = some suffix339 := by decide +kernel

private theorem ok_root_2_0_11_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.l suffix339 = some suffix372 := by decide +kernel

private theorem ok_root_2_0_11_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.r suffix372 = some suffix405 := by decide +kernel

private theorem ok_root_2_0_11_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.l suffix405 = some suffix406 := by decide +kernel

private theorem ok_root_2_0_11_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.r suffix406 = some suffix407 := by decide +kernel

private theorem ok_root_2_0_11_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.l suffix407 = some suffix408 := by decide +kernel

private theorem ok_root_2_0_11_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.r suffix408 = some suffix409 := by decide +kernel

private theorem ok_root_2_0_11_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.l suffix409 = some suffix410 := by decide +kernel

private theorem ok_root_2_0_11_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.r suffix410 = some suffix411 := by decide +kernel

private theorem ok_root_2_0_11_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.l suffix411 = some suffix412 := by decide +kernel

private theorem ok_root_2_0_11_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.r suffix412 = some suffix413 := by decide +kernel

private theorem ok_root_2_0_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.l T3_2.r T4_0.l T5_11.l suffix153 = some suffix413 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_8.l T3_2.r T4_0.l T5_11.l suffix154 = some suffix413
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix239)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix235)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix155)
            · exact ok_root_2_0_11_b20_b0
            · exact ok_root_2_0_11_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix157)
            · exact ok_root_2_0_11_b20_b2
            · exact ok_root_2_0_11_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix191)
            · exact ok_root_2_0_11_b20_b4
            · exact ok_root_2_0_11_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix215)
            · exact ok_root_2_0_11_b20_b6
            · exact ok_root_2_0_11_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix235)
            · exact ok_root_2_0_11_b20_b8
            · exact ok_root_2_0_11_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix235)
            · exact ok_root_2_0_11_b20_b10
            · exact ok_root_2_0_11_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix236)
            · exact ok_root_2_0_11_b20_b12
            · exact ok_root_2_0_11_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix238)
            · exact ok_root_2_0_11_b20_b14
            · exact ok_root_2_0_11_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix405)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix270)
            · exact ok_root_2_0_11_b20_b16
            · exact ok_root_2_0_11_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix272)
            · exact ok_root_2_0_11_b20_b18
            · exact ok_root_2_0_11_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix306)
            · exact ok_root_2_0_11_b20_b20
            · exact ok_root_2_0_11_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix372)
            · exact ok_root_2_0_11_b20_b22
            · exact ok_root_2_0_11_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
            · exact ok_root_2_0_11_b20_b24
            · exact ok_root_2_0_11_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
            · exact ok_root_2_0_11_b20_b26
            · exact ok_root_2_0_11_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix410)
            · exact ok_root_2_0_11_b20_b28
            · exact ok_root_2_0_11_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix412)
            · exact ok_root_2_0_11_b20_b30
            · exact ok_root_2_0_11_b20_b31

private theorem ok_root_2_0_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.l T3_2.r T4_0.l T5_11.r suffix413 = some suffix423 := by decide +kernel

private theorem ok_root_2_0_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.l T3_2.r T4_0.r T5_11.l suffix423 = some suffix432 := by decide +kernel

private theorem ok_root_2_0_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.l T3_2.r T4_0.r T5_11.r suffix432 = some suffix437 := by decide +kernel

private theorem ok_root_2_0_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.r T3_2.l T4_0.l T5_11.l suffix437 = some suffix437 := by decide +kernel

private theorem ok_root_2_0_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.r T3_2.l T4_0.l T5_11.r suffix437 = some suffix437 := by decide +kernel

private theorem ok_root_2_0_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.r T3_2.l T4_0.r T5_11.l suffix437 = some suffix437 := by decide +kernel

private theorem ok_root_2_0_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.r T3_2.l T4_0.r T5_11.r suffix437 = some suffix437 := by decide +kernel

private theorem ok_root_2_0_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.r T3_2.r T4_0.l T5_11.l suffix437 = some suffix440 := by decide +kernel

private theorem ok_root_2_0_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.r T3_2.r T4_0.l T5_11.r suffix440 = some suffix440 := by decide +kernel

private theorem ok_root_2_0_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.r T3_2.r T4_0.r T5_11.l suffix440 = some suffix440 := by decide +kernel

private theorem ok_root_2_0_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.r T3_2.r T4_0.r T5_11.r suffix440 = some suffix440 := by decide +kernel

private theorem ok_root_2_0_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_2.v).add T4_0.v).add T5_11.v) T1_2 T2_8 T3_2 T4_0 T5_11 suffix139 = some suffix440 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_8 T3_2 T4_0 T5_11 suffix140 = some suffix440
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix140)
            · exact ok_root_2_0_11_b0
            · exact ok_root_2_0_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix140)
            · exact ok_root_2_0_11_b2
            · exact ok_root_2_0_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix146)
            · exact ok_root_2_0_11_b4
            · exact ok_root_2_0_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_0_11_b6
            · exact ok_root_2_0_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_0_11_b8
            · exact ok_root_2_0_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_0_11_b10
            · exact ok_root_2_0_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_0_11_b12
            · exact ok_root_2_0_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_0_11_b14
            · exact ok_root_2_0_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix152)
            · exact ok_root_2_0_11_b16
            · exact ok_root_2_0_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
            · exact ok_root_2_0_11_b18
            · exact ok_root_2_0_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix413)
            · exact ok_root_2_0_11_b20
            · exact ok_root_2_0_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
            · exact ok_root_2_0_11_b22
            · exact ok_root_2_0_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
            · exact ok_root_2_0_11_b24
            · exact ok_root_2_0_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
            · exact ok_root_2_0_11_b26
            · exact ok_root_2_0_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_2_0_11_b28
            · exact ok_root_2_0_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_2_0_11_b30
            · exact ok_root_2_0_11_b31

private theorem ok_root_2_0 : run_root_2 T4_0 suffix16 = some suffix440 := by
  have h12 : allH [] run_root_2_0 suffix440 = some suffix440 := rfl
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

private theorem ok_root_2_1 : run_root_2 T4_1 suffix440 = some suffix442 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix442 = some suffix450 := by decide +kernel

private noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_2.v).add T4_11.v).add v.v) T1_2 T2_8 T3_2 T4_11 v

private theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix450 = some suffix450 := by decide +kernel

private theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix450 = some suffix450 := by decide +kernel

private theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix450 = some suffix450 := by decide +kernel

private theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix450 = some suffix450 := by decide +kernel

private theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix450 = some suffix450 := by decide +kernel

private theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix450 = some suffix450 := by decide +kernel

private theorem ok_root_2_11_6 : run_root_2_11 T5_6 suffix450 = some suffix450 := by decide +kernel

private theorem ok_root_2_11_7 : run_root_2_11 T5_7 suffix450 = some suffix450 := by decide +kernel

private theorem ok_root_2_11_8 : run_root_2_11 T5_8 suffix450 = some suffix450 := by decide +kernel

private theorem ok_root_2_11_9 : run_root_2_11 T5_9 suffix450 = some suffix454 := by decide +kernel

private theorem ok_root_2_11_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_2.l T4_11.l T5_10.l suffix455 = some suffix456 := by decide +kernel

private theorem ok_root_2_11_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_2.l T4_11.l T5_10.r suffix456 = some suffix457 := by decide +kernel

private theorem ok_root_2_11_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_2.l T4_11.r T5_10.l suffix457 = some suffix457 := by decide +kernel

private theorem ok_root_2_11_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_2.l T4_11.r T5_10.r suffix457 = some suffix458 := by decide +kernel

private theorem ok_root_2_11_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_2.r T4_11.l T5_10.l suffix458 = some suffix459 := by decide +kernel

private theorem ok_root_2_11_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_2.r T4_11.l T5_10.r suffix459 = some suffix460 := by decide +kernel

private theorem ok_root_2_11_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_2.r T4_11.r T5_10.l suffix460 = some suffix461 := by decide +kernel

private theorem ok_root_2_11_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_2.r T4_11.r T5_10.r suffix461 = some suffix470 := by decide +kernel

private theorem ok_root_2_11_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_2.l T4_11.l T5_10.l suffix470 = some suffix470 := by decide +kernel

private theorem ok_root_2_11_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_2.l T4_11.l T5_10.r suffix470 = some suffix470 := by decide +kernel

private theorem ok_root_2_11_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_2.l T4_11.r T5_10.l suffix470 = some suffix470 := by decide +kernel

private theorem ok_root_2_11_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_2.l T4_11.r T5_10.r suffix470 = some suffix470 := by decide +kernel

private theorem ok_root_2_11_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_2.r T4_11.l T5_10.l suffix470 = some suffix470 := by decide +kernel

private theorem ok_root_2_11_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_2.r T4_11.l T5_10.r suffix470 = some suffix470 := by decide +kernel

private theorem ok_root_2_11_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_2.r T4_11.r T5_10.l suffix470 = some suffix470 := by decide +kernel

private theorem ok_root_2_11_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_2.r T4_11.r T5_10.r suffix470 = some suffix470 := by decide +kernel

private theorem ok_root_2_11_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_2.l T4_11.l T5_10.l suffix470 = some suffix477 := by decide +kernel

private theorem ok_root_2_11_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_2.l T4_11.l T5_10.r suffix477 = some suffix510 := by decide +kernel

private theorem ok_root_2_11_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_2.l T4_11.r T5_10.l suffix510 = some suffix514 := by decide +kernel

private theorem ok_root_2_11_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_2.l T4_11.r T5_10.r suffix514 = some suffix550 := by decide +kernel

private theorem ok_root_2_11_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_2.r T4_11.l T5_10.l suffix550 = some suffix593 := by decide +kernel

private theorem ok_root_2_11_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_2.r T4_11.l T5_10.r suffix593 = some suffix716 := by decide +kernel

private theorem ok_root_2_11_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_2.r T4_11.r T5_10.l suffix716 = some suffix760 := by decide +kernel

private theorem ok_root_2_11_10_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.l suffix761 = some suffix762 := by decide +kernel

private theorem ok_root_2_11_10_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.r suffix762 = some suffix763 := by decide +kernel

private theorem ok_root_2_11_10_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.l suffix763 = some suffix764 := by decide +kernel

private theorem ok_root_2_11_10_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.r suffix764 = some suffix765 := by decide +kernel

private theorem ok_root_2_11_10_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.l suffix765 = some suffix766 := by decide +kernel

private theorem ok_root_2_11_10_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.r suffix766 = some suffix767 := by decide +kernel

private theorem ok_root_2_11_10_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.l suffix767 = some suffix768 := by decide +kernel

private theorem ok_root_2_11_10_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.r suffix768 = some suffix801 := by decide +kernel

private theorem ok_root_2_11_10_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.l suffix801 = some suffix802 := by decide +kernel

private theorem ok_root_2_11_10_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.r suffix802 = some suffix803 := by decide +kernel

private theorem ok_root_2_11_10_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.l suffix803 = some suffix803 := by decide +kernel

private theorem ok_root_2_11_10_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.r suffix803 = some suffix804 := by decide +kernel

private theorem ok_root_2_11_10_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.l suffix804 = some suffix805 := by decide +kernel

private theorem ok_root_2_11_10_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.r suffix805 = some suffix806 := by decide +kernel

private theorem ok_root_2_11_10_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.l suffix806 = some suffix807 := by decide +kernel

private theorem ok_root_2_11_10_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.r suffix807 = some suffix808 := by decide +kernel

private theorem ok_root_2_11_10_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.l suffix808 = some suffix841 := by decide +kernel

private theorem ok_root_2_11_10_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.r suffix841 = some suffix874 := by decide +kernel

private theorem ok_root_2_11_10_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.l suffix874 = some suffix905 := by decide +kernel

private theorem ok_root_2_11_10_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.r suffix905 = some suffix938 := by decide +kernel

private theorem ok_root_2_11_10_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.l suffix938 = some suffix971 := by decide +kernel

private theorem ok_root_2_11_10_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.r suffix971 = some suffix1004 := by decide +kernel

private theorem ok_root_2_11_10_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.l suffix1004 = some suffix1037 := by decide +kernel

private theorem ok_root_2_11_10_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.r suffix1037 = some suffix1070 := by decide +kernel

private theorem ok_root_2_11_10_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.l suffix1070 = some suffix1071 := by decide +kernel

private theorem ok_root_2_11_10_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.r suffix1071 = some suffix1072 := by decide +kernel

private theorem ok_root_2_11_10_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.l suffix1072 = some suffix1073 := by decide +kernel

private theorem ok_root_2_11_10_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.r suffix1073 = some suffix1074 := by decide +kernel

private theorem ok_root_2_11_10_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.l suffix1074 = some suffix1075 := by decide +kernel

private theorem ok_root_2_11_10_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.r suffix1075 = some suffix1076 := by decide +kernel

private theorem ok_root_2_11_10_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.l suffix1076 = some suffix1077 := by decide +kernel

private theorem ok_root_2_11_10_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.r suffix1077 = some suffix1078 := by decide +kernel

private theorem ok_root_2_11_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_2.r T4_11.r T5_10.r suffix760 = some suffix1078 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_8.l T3_2.r T4_11.r T5_10.r suffix761 = some suffix1078
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix808)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix801)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix762)
            · exact ok_root_2_11_10_b23_b0
            · exact ok_root_2_11_10_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix764)
            · exact ok_root_2_11_10_b23_b2
            · exact ok_root_2_11_10_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix766)
            · exact ok_root_2_11_10_b23_b4
            · exact ok_root_2_11_10_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix768)
            · exact ok_root_2_11_10_b23_b6
            · exact ok_root_2_11_10_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix802)
            · exact ok_root_2_11_10_b23_b8
            · exact ok_root_2_11_10_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix803)
            · exact ok_root_2_11_10_b23_b10
            · exact ok_root_2_11_10_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
            · exact ok_root_2_11_10_b23_b12
            · exact ok_root_2_11_10_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix807)
            · exact ok_root_2_11_10_b23_b14
            · exact ok_root_2_11_10_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix938)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix841)
            · exact ok_root_2_11_10_b23_b16
            · exact ok_root_2_11_10_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_2_11_10_b23_b18
            · exact ok_root_2_11_10_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
            · exact ok_root_2_11_10_b23_b20
            · exact ok_root_2_11_10_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1037)
            · exact ok_root_2_11_10_b23_b22
            · exact ok_root_2_11_10_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1074)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_2_11_10_b23_b24
            · exact ok_root_2_11_10_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1073)
            · exact ok_root_2_11_10_b23_b26
            · exact ok_root_2_11_10_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1075)
            · exact ok_root_2_11_10_b23_b28
            · exact ok_root_2_11_10_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
            · exact ok_root_2_11_10_b23_b30
            · exact ok_root_2_11_10_b23_b31

private theorem ok_root_2_11_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_2.l T4_11.l T5_10.l suffix1078 = some suffix1078 := by decide +kernel

private theorem ok_root_2_11_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_2.l T4_11.l T5_10.r suffix1078 = some suffix1078 := by decide +kernel

private theorem ok_root_2_11_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_2.l T4_11.r T5_10.l suffix1078 = some suffix1078 := by decide +kernel

private theorem ok_root_2_11_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_2.l T4_11.r T5_10.r suffix1078 = some suffix1078 := by decide +kernel

private theorem ok_root_2_11_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_2.r T4_11.l T5_10.l suffix1078 = some suffix1079 := by decide +kernel

private theorem ok_root_2_11_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_2.r T4_11.l T5_10.r suffix1079 = some suffix1080 := by decide +kernel

private theorem ok_root_2_11_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_2.r T4_11.r T5_10.l suffix1080 = some suffix1081 := by decide +kernel

private theorem ok_root_2_11_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_2.r T4_11.r T5_10.r suffix1081 = some suffix1082 := by decide +kernel

private theorem ok_root_2_11_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_2.v).add T4_11.v).add T5_10.v) T1_2 T2_8 T3_2 T4_11 T5_10 suffix454 = some suffix1082 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_8 T3_2 T4_11 T5_10 suffix455 = some suffix1082
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix458)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix456)
            · exact ok_root_2_11_10_b0
            · exact ok_root_2_11_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix457)
            · exact ok_root_2_11_10_b2
            · exact ok_root_2_11_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix459)
            · exact ok_root_2_11_10_b4
            · exact ok_root_2_11_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix461)
            · exact ok_root_2_11_10_b6
            · exact ok_root_2_11_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_11_10_b8
            · exact ok_root_2_11_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_11_10_b10
            · exact ok_root_2_11_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_11_10_b12
            · exact ok_root_2_11_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_11_10_b14
            · exact ok_root_2_11_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix550)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
            · exact ok_root_2_11_10_b16
            · exact ok_root_2_11_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
            · exact ok_root_2_11_10_b18
            · exact ok_root_2_11_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
            · exact ok_root_2_11_10_b20
            · exact ok_root_2_11_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix760)
            · exact ok_root_2_11_10_b22
            · exact ok_root_2_11_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
            · exact ok_root_2_11_10_b24
            · exact ok_root_2_11_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
            · exact ok_root_2_11_10_b26
            · exact ok_root_2_11_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1079)
            · exact ok_root_2_11_10_b28
            · exact ok_root_2_11_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1081)
            · exact ok_root_2_11_10_b30
            · exact ok_root_2_11_10_b31

private theorem ok_root_2_11_11 : run_root_2_11 T5_11 suffix1082 = some suffix1290 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix450 = some suffix1290 := by
  have h12 : allH [] run_root_2_11 suffix1290 = some suffix1290 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix16 = some suffix1290 := by
  have h12 : allH [] run_root_2 suffix1290 = some suffix1290 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_8.v).add T3_3.v).add v.v) T1_2 T2_8 T3_3 v L5

private noncomputable def run_root_3_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_3.v).add T4_0.v).add v.v) T1_2 T2_8 T3_3 T4_0 v

private theorem ok_root_3_0_0 : run_root_3_0 T5_0 suffix1290 = some suffix1295 := by decide +kernel

private theorem ok_root_3_0_1 : run_root_3_0 T5_1 suffix1295 = some suffix1295 := by decide +kernel

private theorem ok_root_3_0_2 : run_root_3_0 T5_2 suffix1295 = some suffix1295 := by decide +kernel

private theorem ok_root_3_0_3 : run_root_3_0 T5_3 suffix1295 = some suffix1295 := by decide +kernel

private theorem ok_root_3_0_4 : run_root_3_0 T5_4 suffix1295 = some suffix1295 := by decide +kernel

private theorem ok_root_3_0_5 : run_root_3_0 T5_5 suffix1295 = some suffix1295 := by decide +kernel

private theorem ok_root_3_0_6 : run_root_3_0 T5_6 suffix1295 = some suffix1295 := by decide +kernel

private theorem ok_root_3_0_7 : run_root_3_0 T5_7 suffix1295 = some suffix1295 := by decide +kernel

private theorem ok_root_3_0_8 : run_root_3_0 T5_8 suffix1295 = some suffix1295 := by decide +kernel

private theorem ok_root_3_0_9 : run_root_3_0 T5_9 suffix1295 = some suffix1296 := by decide +kernel

private theorem ok_root_3_0_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.l T4_0.l T5_10.l suffix1297 = some suffix1298 := by decide +kernel

private theorem ok_root_3_0_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.l T4_0.l T5_10.r suffix1298 = some suffix1307 := by decide +kernel

private theorem ok_root_3_0_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.l T4_0.r T5_10.l suffix1307 = some suffix1307 := by decide +kernel

private theorem ok_root_3_0_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.l T4_0.r T5_10.r suffix1307 = some suffix1308 := by decide +kernel

private theorem ok_root_3_0_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.r T4_0.l T5_10.l suffix1308 = some suffix1308 := by decide +kernel

private theorem ok_root_3_0_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.r T4_0.l T5_10.r suffix1308 = some suffix1311 := by decide +kernel

private theorem ok_root_3_0_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.r T4_0.r T5_10.l suffix1311 = some suffix1311 := by decide +kernel

private theorem ok_root_3_0_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.r T4_0.r T5_10.r suffix1311 = some suffix1312 := by decide +kernel

private theorem ok_root_3_0_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.l T4_0.l T5_10.l suffix1312 = some suffix1312 := by decide +kernel

private theorem ok_root_3_0_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.l T4_0.l T5_10.r suffix1312 = some suffix1313 := by decide +kernel

private theorem ok_root_3_0_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.l T4_0.r T5_10.l suffix1313 = some suffix1313 := by decide +kernel

private theorem ok_root_3_0_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.l T4_0.r T5_10.r suffix1313 = some suffix1313 := by decide +kernel

private theorem ok_root_3_0_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.r T4_0.l T5_10.l suffix1313 = some suffix1313 := by decide +kernel

private theorem ok_root_3_0_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.r T4_0.l T5_10.r suffix1313 = some suffix1314 := by decide +kernel

private theorem ok_root_3_0_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.r T4_0.r T5_10.l suffix1314 = some suffix1314 := by decide +kernel

private theorem ok_root_3_0_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.r T4_0.r T5_10.r suffix1314 = some suffix1314 := by decide +kernel

private theorem ok_root_3_0_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.l T4_0.l T5_10.l suffix1314 = some suffix1323 := by decide +kernel

private theorem ok_root_3_0_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.l suffix1324 = some suffix1325 := by decide +kernel

private theorem ok_root_3_0_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.r suffix1325 = some suffix1358 := by decide +kernel

private theorem ok_root_3_0_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.l suffix1358 = some suffix1359 := by decide +kernel

private theorem ok_root_3_0_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.r suffix1359 = some suffix1360 := by decide +kernel

private theorem ok_root_3_0_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.l suffix1360 = some suffix1361 := by decide +kernel

private theorem ok_root_3_0_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.r suffix1361 = some suffix1391 := by decide +kernel

private theorem ok_root_3_0_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.l suffix1391 = some suffix1392 := by decide +kernel

private theorem ok_root_3_0_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.r suffix1392 = some suffix1393 := by decide +kernel

private theorem ok_root_3_0_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.l suffix1393 = some suffix1394 := by decide +kernel

private theorem ok_root_3_0_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.r suffix1394 = some suffix1395 := by decide +kernel

private theorem ok_root_3_0_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.l suffix1395 = some suffix1396 := by decide +kernel

private theorem ok_root_3_0_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.r suffix1396 = some suffix1397 := by decide +kernel

private theorem ok_root_3_0_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.l suffix1397 = some suffix1398 := by decide +kernel

private theorem ok_root_3_0_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.r suffix1398 = some suffix1399 := by decide +kernel

private theorem ok_root_3_0_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.l suffix1399 = some suffix1400 := by decide +kernel

private theorem ok_root_3_0_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.r suffix1400 = some suffix1401 := by decide +kernel

private theorem ok_root_3_0_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.l suffix1401 = some suffix1434 := by decide +kernel

private theorem ok_root_3_0_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.r suffix1434 = some suffix1467 := by decide +kernel

private theorem ok_root_3_0_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.l suffix1467 = some suffix1468 := by decide +kernel

private theorem ok_root_3_0_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.r suffix1468 = some suffix1501 := by decide +kernel

private theorem ok_root_3_0_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.l suffix1501 = some suffix1531 := by decide +kernel

private theorem ok_root_3_0_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.r suffix1531 = some suffix1564 := by decide +kernel

private theorem ok_root_3_0_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.l suffix1564 = some suffix1565 := by decide +kernel

private theorem ok_root_3_0_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.r suffix1565 = some suffix1598 := by decide +kernel

private theorem ok_root_3_0_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.l suffix1598 = some suffix1599 := by decide +kernel

private theorem ok_root_3_0_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.r suffix1599 = some suffix1632 := by decide +kernel

private theorem ok_root_3_0_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.l suffix1632 = some suffix1633 := by decide +kernel

private theorem ok_root_3_0_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.r suffix1633 = some suffix1660 := by decide +kernel

private theorem ok_root_3_0_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.l suffix1660 = some suffix1661 := by decide +kernel

private theorem ok_root_3_0_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.r suffix1661 = some suffix1694 := by decide +kernel

private theorem ok_root_3_0_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.l suffix1694 = some suffix1695 := by decide +kernel

private theorem ok_root_3_0_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.r suffix1695 = some suffix1728 := by decide +kernel

private theorem ok_root_3_0_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.l T4_0.l T5_10.r suffix1323 = some suffix1728 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_8.l T3_3.l T4_0.l T5_10.r suffix1324 = some suffix1728
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
            · exact ok_root_3_0_10_b17_b0
            · exact ok_root_3_0_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
            · exact ok_root_3_0_10_b17_b2
            · exact ok_root_3_0_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1361)
            · exact ok_root_3_0_10_b17_b4
            · exact ok_root_3_0_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1392)
            · exact ok_root_3_0_10_b17_b6
            · exact ok_root_3_0_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1397)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1394)
            · exact ok_root_3_0_10_b17_b8
            · exact ok_root_3_0_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
            · exact ok_root_3_0_10_b17_b10
            · exact ok_root_3_0_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
            · exact ok_root_3_0_10_b17_b12
            · exact ok_root_3_0_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
            · exact ok_root_3_0_10_b17_b14
            · exact ok_root_3_0_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1434)
            · exact ok_root_3_0_10_b17_b16
            · exact ok_root_3_0_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1468)
            · exact ok_root_3_0_10_b17_b18
            · exact ok_root_3_0_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1531)
            · exact ok_root_3_0_10_b17_b20
            · exact ok_root_3_0_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1565)
            · exact ok_root_3_0_10_b17_b22
            · exact ok_root_3_0_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
            · exact ok_root_3_0_10_b17_b24
            · exact ok_root_3_0_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
            · exact ok_root_3_0_10_b17_b26
            · exact ok_root_3_0_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_3_0_10_b17_b28
            · exact ok_root_3_0_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1695)
            · exact ok_root_3_0_10_b17_b30
            · exact ok_root_3_0_10_b17_b31

private theorem ok_root_3_0_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.l T4_0.r T5_10.l suffix1728 = some suffix1729 := by decide +kernel

private theorem ok_root_3_0_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.l T4_0.r T5_10.r suffix1729 = some suffix1742 := by decide +kernel

private theorem ok_root_3_0_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.r T4_0.l T5_10.l suffix1742 = some suffix1743 := by decide +kernel

private theorem ok_root_3_0_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.r T4_0.l T5_10.r suffix1743 = some suffix1846 := by decide +kernel

private theorem ok_root_3_0_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.r T4_0.r T5_10.l suffix1846 = some suffix1847 := by decide +kernel

private theorem ok_root_3_0_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.r T4_0.r T5_10.r suffix1847 = some suffix1859 := by decide +kernel

private theorem ok_root_3_0_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.l T4_0.l T5_10.l suffix1859 = some suffix1860 := by decide +kernel

private theorem ok_root_3_0_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.l T4_0.l T5_10.r suffix1860 = some suffix1873 := by decide +kernel

private theorem ok_root_3_0_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.l T4_0.r T5_10.l suffix1873 = some suffix1873 := by decide +kernel

private theorem ok_root_3_0_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.l T4_0.r T5_10.r suffix1873 = some suffix1874 := by decide +kernel

private theorem ok_root_3_0_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.r T4_0.l T5_10.l suffix1874 = some suffix1875 := by decide +kernel

private theorem ok_root_3_0_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.r T4_0.l T5_10.r suffix1875 = some suffix1887 := by decide +kernel

private theorem ok_root_3_0_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.r T4_0.r T5_10.l suffix1887 = some suffix1887 := by decide +kernel

private theorem ok_root_3_0_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.r T4_0.r T5_10.r suffix1887 = some suffix1890 := by decide +kernel

private theorem ok_root_3_0_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_3.v).add T4_0.v).add T5_10.v) T1_2 T2_8 T3_3 T4_0 T5_10 suffix1296 = some suffix1890 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_8 T3_3 T4_0 T5_10 suffix1297 = some suffix1890
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
            · exact ok_root_3_0_10_b0
            · exact ok_root_3_0_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1307)
            · exact ok_root_3_0_10_b2
            · exact ok_root_3_0_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1308)
            · exact ok_root_3_0_10_b4
            · exact ok_root_3_0_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
            · exact ok_root_3_0_10_b6
            · exact ok_root_3_0_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
            · exact ok_root_3_0_10_b8
            · exact ok_root_3_0_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
            · exact ok_root_3_0_10_b10
            · exact ok_root_3_0_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
            · exact ok_root_3_0_10_b12
            · exact ok_root_3_0_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
            · exact ok_root_3_0_10_b14
            · exact ok_root_3_0_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1859)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1742)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1323)
            · exact ok_root_3_0_10_b16
            · exact ok_root_3_0_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
            · exact ok_root_3_0_10_b18
            · exact ok_root_3_0_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1743)
            · exact ok_root_3_0_10_b20
            · exact ok_root_3_0_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1847)
            · exact ok_root_3_0_10_b22
            · exact ok_root_3_0_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1874)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1860)
            · exact ok_root_3_0_10_b24
            · exact ok_root_3_0_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1873)
            · exact ok_root_3_0_10_b26
            · exact ok_root_3_0_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1875)
            · exact ok_root_3_0_10_b28
            · exact ok_root_3_0_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
            · exact ok_root_3_0_10_b30
            · exact ok_root_3_0_10_b31

private theorem ok_root_3_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.l T3_3.l T4_0.l T5_11.l suffix1891 = some suffix1904 := by decide +kernel

private theorem ok_root_3_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.l T3_3.l T4_0.l T5_11.r suffix1904 = some suffix1907 := by decide +kernel

private theorem ok_root_3_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.l T3_3.l T4_0.r T5_11.l suffix1907 = some suffix1912 := by decide +kernel

private theorem ok_root_3_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.l T3_3.l T4_0.r T5_11.r suffix1912 = some suffix1914 := by decide +kernel

private theorem ok_root_3_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.l T3_3.r T4_0.l T5_11.l suffix1914 = some suffix1919 := by decide +kernel

private theorem ok_root_3_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.l T3_3.r T4_0.l T5_11.r suffix1919 = some suffix1919 := by decide +kernel

private theorem ok_root_3_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.l T3_3.r T4_0.r T5_11.l suffix1919 = some suffix1922 := by decide +kernel

private theorem ok_root_3_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.l T3_3.r T4_0.r T5_11.r suffix1922 = some suffix1923 := by decide +kernel

private theorem ok_root_3_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.r T3_3.l T4_0.l T5_11.l suffix1923 = some suffix1924 := by decide +kernel

private theorem ok_root_3_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.r T3_3.l T4_0.l T5_11.r suffix1924 = some suffix1924 := by decide +kernel

private theorem ok_root_3_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.r T3_3.l T4_0.r T5_11.l suffix1924 = some suffix1924 := by decide +kernel

private theorem ok_root_3_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.r T3_3.l T4_0.r T5_11.r suffix1924 = some suffix1924 := by decide +kernel

private theorem ok_root_3_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.r T3_3.r T4_0.l T5_11.l suffix1924 = some suffix1925 := by decide +kernel

private theorem ok_root_3_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.r T3_3.r T4_0.l T5_11.r suffix1925 = some suffix1925 := by decide +kernel

private theorem ok_root_3_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.r T3_3.r T4_0.r T5_11.l suffix1925 = some suffix1926 := by decide +kernel

private theorem ok_root_3_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.r T3_3.r T4_0.r T5_11.r suffix1926 = some suffix1926 := by decide +kernel

private theorem ok_root_3_0_11_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.l suffix1927 = some suffix1960 := by decide +kernel

private theorem ok_root_3_0_11_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.r suffix1960 = some suffix1991 := by decide +kernel

private theorem ok_root_3_0_11_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.l suffix1991 = some suffix2024 := by decide +kernel

private theorem ok_root_3_0_11_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.r suffix2024 = some suffix2056 := by decide +kernel

private theorem ok_root_3_0_11_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.l suffix2056 = some suffix2089 := by decide +kernel

private theorem ok_root_3_0_11_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.r suffix2089 = some suffix2106 := by decide +kernel

private theorem ok_root_3_0_11_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.l suffix2106 = some suffix2139 := by decide +kernel

private theorem ok_root_3_0_11_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.r suffix2139 = some suffix2170 := by decide +kernel

private theorem ok_root_3_0_11_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.l suffix2170 = some suffix2171 := by decide +kernel

private theorem ok_root_3_0_11_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.r suffix2171 = some suffix2172 := by decide +kernel

private theorem ok_root_3_0_11_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.l suffix2172 = some suffix2173 := by decide +kernel

private theorem ok_root_3_0_11_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.r suffix2173 = some suffix2174 := by decide +kernel

private theorem ok_root_3_0_11_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.l suffix2174 = some suffix2175 := by decide +kernel

private theorem ok_root_3_0_11_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.r suffix2175 = some suffix2176 := by decide +kernel

private theorem ok_root_3_0_11_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.l suffix2176 = some suffix2201 := by decide +kernel

private theorem ok_root_3_0_11_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.r suffix2201 = some suffix2220 := by decide +kernel

private theorem ok_root_3_0_11_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.l suffix2220 = some suffix2253 := by decide +kernel

private theorem ok_root_3_0_11_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.r suffix2253 = some suffix2286 := by decide +kernel

private theorem ok_root_3_0_11_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.l suffix2286 = some suffix2319 := by decide +kernel

private theorem ok_root_3_0_11_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.r suffix2319 = some suffix2352 := by decide +kernel

private theorem ok_root_3_0_11_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.l suffix2352 = some suffix2385 := by decide +kernel

private theorem ok_root_3_0_11_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.r suffix2385 = some suffix2416 := by decide +kernel

private theorem ok_root_3_0_11_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.l suffix2416 = some suffix2449 := by decide +kernel

private theorem ok_root_3_0_11_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.r suffix2449 = some suffix2482 := by decide +kernel

private theorem ok_root_3_0_11_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.l suffix2482 = some suffix2515 := by decide +kernel

private theorem ok_root_3_0_11_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.r suffix2515 = some suffix2547 := by decide +kernel

private theorem ok_root_3_0_11_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.l suffix2547 = some suffix2580 := by decide +kernel

private theorem ok_root_3_0_11_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.r suffix2580 = some suffix2612 := by decide +kernel

private theorem ok_root_3_0_11_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.l suffix2612 = some suffix2645 := by decide +kernel

private theorem ok_root_3_0_11_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.r suffix2645 = some suffix2677 := by decide +kernel

private theorem ok_root_3_0_11_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.l suffix2677 = some suffix2710 := by decide +kernel

private theorem ok_root_3_0_11_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.r suffix2710 = some suffix2743 := by decide +kernel

private theorem ok_root_3_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.l T3_3.l T4_0.l T5_11.l suffix1926 = some suffix2743 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_8.l T3_3.l T4_0.l T5_11.l suffix1927 = some suffix2743
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2056)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
            · exact ok_root_3_0_11_b16_b0
            · exact ok_root_3_0_11_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2024)
            · exact ok_root_3_0_11_b16_b2
            · exact ok_root_3_0_11_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
            · exact ok_root_3_0_11_b16_b4
            · exact ok_root_3_0_11_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2139)
            · exact ok_root_3_0_11_b16_b6
            · exact ok_root_3_0_11_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
            · exact ok_root_3_0_11_b16_b8
            · exact ok_root_3_0_11_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2173)
            · exact ok_root_3_0_11_b16_b10
            · exact ok_root_3_0_11_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
            · exact ok_root_3_0_11_b16_b12
            · exact ok_root_3_0_11_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2201)
            · exact ok_root_3_0_11_b16_b14
            · exact ok_root_3_0_11_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2482)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2352)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
            · exact ok_root_3_0_11_b16_b16
            · exact ok_root_3_0_11_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2319)
            · exact ok_root_3_0_11_b16_b18
            · exact ok_root_3_0_11_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2385)
            · exact ok_root_3_0_11_b16_b20
            · exact ok_root_3_0_11_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2449)
            · exact ok_root_3_0_11_b16_b22
            · exact ok_root_3_0_11_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
            · exact ok_root_3_0_11_b16_b24
            · exact ok_root_3_0_11_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2580)
            · exact ok_root_3_0_11_b16_b26
            · exact ok_root_3_0_11_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2645)
            · exact ok_root_3_0_11_b16_b28
            · exact ok_root_3_0_11_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2710)
            · exact ok_root_3_0_11_b16_b30
            · exact ok_root_3_0_11_b16_b31

private theorem ok_root_3_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.l T3_3.l T4_0.l T5_11.r suffix2743 = some suffix2826 := by decide +kernel

private theorem ok_root_3_0_11_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.l suffix2827 = some suffix2843 := by decide +kernel

private theorem ok_root_3_0_11_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.r suffix2843 = some suffix2863 := by decide +kernel

private theorem ok_root_3_0_11_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.l suffix2863 = some suffix2863 := by decide +kernel

private theorem ok_root_3_0_11_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.r suffix2863 = some suffix2864 := by decide +kernel

private theorem ok_root_3_0_11_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.l suffix2864 = some suffix2889 := by decide +kernel

private theorem ok_root_3_0_11_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.r suffix2889 = some suffix2916 := by decide +kernel

private theorem ok_root_3_0_11_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.l suffix2916 = some suffix2917 := by decide +kernel

private theorem ok_root_3_0_11_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.r suffix2917 = some suffix2918 := by decide +kernel

private theorem ok_root_3_0_11_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.r.l T5_11.l.l suffix2918 = some suffix2919 := by decide +kernel

private theorem ok_root_3_0_11_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.r.l T5_11.l.r suffix2919 = some suffix2920 := by decide +kernel

private theorem ok_root_3_0_11_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.r.r T5_11.l.l suffix2920 = some suffix2920 := by decide +kernel

private theorem ok_root_3_0_11_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.r.r T5_11.l.r suffix2920 = some suffix2920 := by decide +kernel

private theorem ok_root_3_0_11_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.r.l T5_11.l.l suffix2920 = some suffix2928 := by decide +kernel

private theorem ok_root_3_0_11_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.r.l T5_11.l.r suffix2928 = some suffix2938 := by decide +kernel

private theorem ok_root_3_0_11_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.r.r T5_11.l.l suffix2938 = some suffix2939 := by decide +kernel

private theorem ok_root_3_0_11_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.r.r T5_11.l.r suffix2939 = some suffix2940 := by decide +kernel

private theorem ok_root_3_0_11_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.l suffix2940 = some suffix2972 := by decide +kernel

private theorem ok_root_3_0_11_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.r suffix2972 = some suffix3005 := by decide +kernel

private theorem ok_root_3_0_11_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.l suffix3005 = some suffix3006 := by decide +kernel

private theorem ok_root_3_0_11_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.r suffix3006 = some suffix3007 := by decide +kernel

private theorem ok_root_3_0_11_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.l suffix3007 = some suffix3040 := by decide +kernel

private theorem ok_root_3_0_11_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.r suffix3040 = some suffix3073 := by decide +kernel

private theorem ok_root_3_0_11_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.l suffix3073 = some suffix3074 := by decide +kernel

private theorem ok_root_3_0_11_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.r suffix3074 = some suffix3095 := by decide +kernel

private theorem ok_root_3_0_11_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.r.l T5_11.l.l suffix3095 = some suffix3096 := by decide +kernel

private theorem ok_root_3_0_11_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.r.l T5_11.l.r suffix3096 = some suffix3097 := by decide +kernel

private theorem ok_root_3_0_11_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.r.r T5_11.l.l suffix3097 = some suffix3098 := by decide +kernel

private theorem ok_root_3_0_11_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.r.r T5_11.l.r suffix3098 = some suffix3099 := by decide +kernel

private theorem ok_root_3_0_11_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.r.l T5_11.l.l suffix3099 = some suffix3131 := by decide +kernel

private theorem ok_root_3_0_11_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.r.l T5_11.l.r suffix3131 = some suffix3164 := by decide +kernel

private theorem ok_root_3_0_11_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.r.r T5_11.l.l suffix3164 = some suffix3165 := by decide +kernel

private theorem ok_root_3_0_11_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.r.r T5_11.l.r suffix3165 = some suffix3177 := by decide +kernel

private theorem ok_root_3_0_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.l T3_3.l T4_0.r T5_11.l suffix2826 = some suffix3177 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_8.l T3_3.l T4_0.r T5_11.l suffix2827 = some suffix3177
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2940)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
            · exact ok_root_3_0_11_b18_b0
            · exact ok_root_3_0_11_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2863)
            · exact ok_root_3_0_11_b18_b2
            · exact ok_root_3_0_11_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
            · exact ok_root_3_0_11_b18_b4
            · exact ok_root_3_0_11_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2917)
            · exact ok_root_3_0_11_b18_b6
            · exact ok_root_3_0_11_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
            · exact ok_root_3_0_11_b18_b8
            · exact ok_root_3_0_11_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2920)
            · exact ok_root_3_0_11_b18_b10
            · exact ok_root_3_0_11_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2928)
            · exact ok_root_3_0_11_b18_b12
            · exact ok_root_3_0_11_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2939)
            · exact ok_root_3_0_11_b18_b14
            · exact ok_root_3_0_11_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3095)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3007)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2972)
            · exact ok_root_3_0_11_b18_b16
            · exact ok_root_3_0_11_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3006)
            · exact ok_root_3_0_11_b18_b18
            · exact ok_root_3_0_11_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3040)
            · exact ok_root_3_0_11_b18_b20
            · exact ok_root_3_0_11_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3074)
            · exact ok_root_3_0_11_b18_b22
            · exact ok_root_3_0_11_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3096)
            · exact ok_root_3_0_11_b18_b24
            · exact ok_root_3_0_11_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3098)
            · exact ok_root_3_0_11_b18_b26
            · exact ok_root_3_0_11_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
            · exact ok_root_3_0_11_b18_b28
            · exact ok_root_3_0_11_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3165)
            · exact ok_root_3_0_11_b18_b30
            · exact ok_root_3_0_11_b18_b31

private theorem ok_root_3_0_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.l T3_3.l T4_0.r T5_11.r suffix3177 = some suffix3318 := by decide +kernel

private theorem ok_root_3_0_11_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.r.l T4_0.l.l T5_11.l.l suffix3319 = some suffix3320 := by decide +kernel

private theorem ok_root_3_0_11_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.r.l T4_0.l.l T5_11.l.r suffix3320 = some suffix3321 := by decide +kernel

private theorem ok_root_3_0_11_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.r.l T4_0.l.r T5_11.l.l suffix3321 = some suffix3346 := by decide +kernel

private theorem ok_root_3_0_11_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.r.l T4_0.l.r T5_11.l.r suffix3346 = some suffix3357 := by decide +kernel

private theorem ok_root_3_0_11_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.r.r T4_0.l.l T5_11.l.l suffix3357 = some suffix3357 := by decide +kernel

private theorem ok_root_3_0_11_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.r.r T4_0.l.l T5_11.l.r suffix3357 = some suffix3357 := by decide +kernel

private theorem ok_root_3_0_11_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.r.r T4_0.l.r T5_11.l.l suffix3357 = some suffix3358 := by decide +kernel

private theorem ok_root_3_0_11_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.r.r T4_0.l.r T5_11.l.r suffix3358 = some suffix3359 := by decide +kernel

private theorem ok_root_3_0_11_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.r.l T4_0.l.l T5_11.l.l suffix3359 = some suffix3360 := by decide +kernel

private theorem ok_root_3_0_11_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.r.l T4_0.l.l T5_11.l.r suffix3360 = some suffix3361 := by decide +kernel

private theorem ok_root_3_0_11_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.r.l T4_0.l.r T5_11.l.l suffix3361 = some suffix3378 := by decide +kernel

private theorem ok_root_3_0_11_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.r.l T4_0.l.r T5_11.l.r suffix3378 = some suffix3387 := by decide +kernel

private theorem ok_root_3_0_11_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.r.r T4_0.l.l T5_11.l.l suffix3387 = some suffix3388 := by decide +kernel

private theorem ok_root_3_0_11_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.r.r T4_0.l.l T5_11.l.r suffix3388 = some suffix3388 := by decide +kernel

private theorem ok_root_3_0_11_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.r.r T4_0.l.r T5_11.l.l suffix3388 = some suffix3389 := by decide +kernel

private theorem ok_root_3_0_11_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.r.r T4_0.l.r T5_11.l.r suffix3389 = some suffix3390 := by decide +kernel

private theorem ok_root_3_0_11_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.r.l T4_0.l.l T5_11.l.l suffix3390 = some suffix3420 := by decide +kernel

private theorem ok_root_3_0_11_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.r.l T4_0.l.l T5_11.l.r suffix3420 = some suffix3421 := by decide +kernel

private theorem ok_root_3_0_11_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.r.l T4_0.l.r T5_11.l.l suffix3421 = some suffix3454 := by decide +kernel

private theorem ok_root_3_0_11_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.r.l T4_0.l.r T5_11.l.r suffix3454 = some suffix3484 := by decide +kernel

private theorem ok_root_3_0_11_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.r.r T4_0.l.l T5_11.l.l suffix3484 = some suffix3485 := by decide +kernel

private theorem ok_root_3_0_11_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.r.r T4_0.l.l T5_11.l.r suffix3485 = some suffix3486 := by decide +kernel

private theorem ok_root_3_0_11_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.r.r T4_0.l.r T5_11.l.l suffix3486 = some suffix3487 := by decide +kernel

private theorem ok_root_3_0_11_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.r.r T4_0.l.r T5_11.l.r suffix3487 = some suffix3488 := by decide +kernel

private theorem ok_root_3_0_11_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.r.l T4_0.l.l T5_11.l.l suffix3488 = some suffix3521 := by decide +kernel

private theorem ok_root_3_0_11_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.r.l T4_0.l.l T5_11.l.r suffix3521 = some suffix3522 := by decide +kernel

private theorem ok_root_3_0_11_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.r.l T4_0.l.r T5_11.l.l suffix3522 = some suffix3555 := by decide +kernel

private theorem ok_root_3_0_11_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.r.l T4_0.l.r T5_11.l.r suffix3555 = some suffix3586 := by decide +kernel

private theorem ok_root_3_0_11_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.r.r T4_0.l.l T5_11.l.l suffix3586 = some suffix3587 := by decide +kernel

private theorem ok_root_3_0_11_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.r.r T4_0.l.l T5_11.l.r suffix3587 = some suffix3588 := by decide +kernel

private theorem ok_root_3_0_11_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.r.r T4_0.l.r T5_11.l.l suffix3588 = some suffix3589 := by decide +kernel

private theorem ok_root_3_0_11_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.r.r T4_0.l.r T5_11.l.r suffix3589 = some suffix3590 := by decide +kernel

private theorem ok_root_3_0_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.l T3_3.r T4_0.l T5_11.l suffix3318 = some suffix3590 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_8.l T3_3.r T4_0.l T5_11.l suffix3319 = some suffix3590
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3390)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3359)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3357)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3320)
            · exact ok_root_3_0_11_b20_b0
            · exact ok_root_3_0_11_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3346)
            · exact ok_root_3_0_11_b20_b2
            · exact ok_root_3_0_11_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3357)
            · exact ok_root_3_0_11_b20_b4
            · exact ok_root_3_0_11_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3358)
            · exact ok_root_3_0_11_b20_b6
            · exact ok_root_3_0_11_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3360)
            · exact ok_root_3_0_11_b20_b8
            · exact ok_root_3_0_11_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3378)
            · exact ok_root_3_0_11_b20_b10
            · exact ok_root_3_0_11_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3388)
            · exact ok_root_3_0_11_b20_b12
            · exact ok_root_3_0_11_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3389)
            · exact ok_root_3_0_11_b20_b14
            · exact ok_root_3_0_11_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3488)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3420)
            · exact ok_root_3_0_11_b20_b16
            · exact ok_root_3_0_11_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3454)
            · exact ok_root_3_0_11_b20_b18
            · exact ok_root_3_0_11_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3485)
            · exact ok_root_3_0_11_b20_b20
            · exact ok_root_3_0_11_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3487)
            · exact ok_root_3_0_11_b20_b22
            · exact ok_root_3_0_11_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3586)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3521)
            · exact ok_root_3_0_11_b20_b24
            · exact ok_root_3_0_11_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3555)
            · exact ok_root_3_0_11_b20_b26
            · exact ok_root_3_0_11_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3587)
            · exact ok_root_3_0_11_b20_b28
            · exact ok_root_3_0_11_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3589)
            · exact ok_root_3_0_11_b20_b30
            · exact ok_root_3_0_11_b20_b31

private theorem ok_root_3_0_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.l T3_3.r T4_0.l T5_11.r suffix3590 = some suffix3614 := by decide +kernel

private theorem ok_root_3_0_11_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.r.l T4_0.r.l T5_11.l.l suffix3615 = some suffix3631 := by decide +kernel

private theorem ok_root_3_0_11_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.r.l T4_0.r.l T5_11.l.r suffix3631 = some suffix3649 := by decide +kernel

private theorem ok_root_3_0_11_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.r.l T4_0.r.r T5_11.l.l suffix3649 = some suffix3650 := by decide +kernel

private theorem ok_root_3_0_11_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.r.l T4_0.r.r T5_11.l.r suffix3650 = some suffix3651 := by decide +kernel

private theorem ok_root_3_0_11_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.r.r T4_0.r.l T5_11.l.l suffix3651 = some suffix3652 := by decide +kernel

private theorem ok_root_3_0_11_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.r.r T4_0.r.l T5_11.l.r suffix3652 = some suffix3653 := by decide +kernel

private theorem ok_root_3_0_11_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_3.r.r T4_0.r.r T5_11.l.l suffix3653 = some suffix3653 := by decide +kernel

private theorem ok_root_3_0_11_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_3.r.r T4_0.r.r T5_11.l.r suffix3653 = some suffix3654 := by decide +kernel

private theorem ok_root_3_0_11_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.r.l T4_0.r.l T5_11.l.l suffix3654 = some suffix3663 := by decide +kernel

private theorem ok_root_3_0_11_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.r.l T4_0.r.l T5_11.l.r suffix3663 = some suffix3675 := by decide +kernel

private theorem ok_root_3_0_11_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.r.l T4_0.r.r T5_11.l.l suffix3675 = some suffix3676 := by decide +kernel

private theorem ok_root_3_0_11_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.r.l T4_0.r.r T5_11.l.r suffix3676 = some suffix3677 := by decide +kernel

private theorem ok_root_3_0_11_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.r.r T4_0.r.l T5_11.l.l suffix3677 = some suffix3678 := by decide +kernel

private theorem ok_root_3_0_11_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.r.r T4_0.r.l T5_11.l.r suffix3678 = some suffix3679 := by decide +kernel

private theorem ok_root_3_0_11_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_3.r.r T4_0.r.r T5_11.l.l suffix3679 = some suffix3680 := by decide +kernel

private theorem ok_root_3_0_11_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_3.r.r T4_0.r.r T5_11.l.r suffix3680 = some suffix3681 := by decide +kernel

private theorem ok_root_3_0_11_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.r.l T4_0.r.l T5_11.l.l suffix3681 = some suffix3714 := by decide +kernel

private theorem ok_root_3_0_11_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.r.l T4_0.r.l T5_11.l.r suffix3714 = some suffix3747 := by decide +kernel

private theorem ok_root_3_0_11_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.r.l T4_0.r.r T5_11.l.l suffix3747 = some suffix3748 := by decide +kernel

private theorem ok_root_3_0_11_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.r.l T4_0.r.r T5_11.l.r suffix3748 = some suffix3772 := by decide +kernel

private theorem ok_root_3_0_11_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.r.r T4_0.r.l T5_11.l.l suffix3772 = some suffix3773 := by decide +kernel

private theorem ok_root_3_0_11_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.r.r T4_0.r.l T5_11.l.r suffix3773 = some suffix3787 := by decide +kernel

private theorem ok_root_3_0_11_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_3.r.r T4_0.r.r T5_11.l.l suffix3787 = some suffix3788 := by decide +kernel

private theorem ok_root_3_0_11_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_3.r.r T4_0.r.r T5_11.l.r suffix3788 = some suffix3789 := by decide +kernel

private theorem ok_root_3_0_11_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.r.l T4_0.r.l T5_11.l.l suffix3789 = some suffix3822 := by decide +kernel

private theorem ok_root_3_0_11_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.r.l T4_0.r.l T5_11.l.r suffix3822 = some suffix3855 := by decide +kernel

private theorem ok_root_3_0_11_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.r.l T4_0.r.r T5_11.l.l suffix3855 = some suffix3856 := by decide +kernel

private theorem ok_root_3_0_11_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.r.l T4_0.r.r T5_11.l.r suffix3856 = some suffix3880 := by decide +kernel

private theorem ok_root_3_0_11_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.r.r T4_0.r.l T5_11.l.l suffix3880 = some suffix3899 := by decide +kernel

private theorem ok_root_3_0_11_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.r.r T4_0.r.l T5_11.l.r suffix3899 = some suffix3924 := by decide +kernel

private theorem ok_root_3_0_11_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_3.r.r T4_0.r.r T5_11.l.l suffix3924 = some suffix3925 := by decide +kernel

private theorem ok_root_3_0_11_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_3.r.r T4_0.r.r T5_11.l.r suffix3925 = some suffix3940 := by decide +kernel

private theorem ok_root_3_0_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.l T3_3.r T4_0.r T5_11.l suffix3614 = some suffix3940 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_8.l T3_3.r T4_0.r T5_11.l suffix3615 = some suffix3940
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3681)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3654)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3631)
            · exact ok_root_3_0_11_b22_b0
            · exact ok_root_3_0_11_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3650)
            · exact ok_root_3_0_11_b22_b2
            · exact ok_root_3_0_11_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
            · exact ok_root_3_0_11_b22_b4
            · exact ok_root_3_0_11_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
            · exact ok_root_3_0_11_b22_b6
            · exact ok_root_3_0_11_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3677)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3663)
            · exact ok_root_3_0_11_b22_b8
            · exact ok_root_3_0_11_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3676)
            · exact ok_root_3_0_11_b22_b10
            · exact ok_root_3_0_11_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3678)
            · exact ok_root_3_0_11_b22_b12
            · exact ok_root_3_0_11_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3680)
            · exact ok_root_3_0_11_b22_b14
            · exact ok_root_3_0_11_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3789)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3772)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
            · exact ok_root_3_0_11_b22_b16
            · exact ok_root_3_0_11_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
            · exact ok_root_3_0_11_b22_b18
            · exact ok_root_3_0_11_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3773)
            · exact ok_root_3_0_11_b22_b20
            · exact ok_root_3_0_11_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
            · exact ok_root_3_0_11_b22_b22
            · exact ok_root_3_0_11_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3822)
            · exact ok_root_3_0_11_b22_b24
            · exact ok_root_3_0_11_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
            · exact ok_root_3_0_11_b22_b26
            · exact ok_root_3_0_11_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3899)
            · exact ok_root_3_0_11_b22_b28
            · exact ok_root_3_0_11_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3925)
            · exact ok_root_3_0_11_b22_b30
            · exact ok_root_3_0_11_b22_b31

private theorem ok_root_3_0_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.l T3_3.r T4_0.r T5_11.r suffix3940 = some suffix4047 := by decide +kernel

private theorem ok_root_3_0_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.r T3_3.l T4_0.l T5_11.l suffix4047 = some suffix4084 := by decide +kernel

private theorem ok_root_3_0_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.r T3_3.l T4_0.l T5_11.r suffix4084 = some suffix4088 := by decide +kernel

private theorem ok_root_3_0_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.r T3_3.l T4_0.r T5_11.l suffix4088 = some suffix4097 := by decide +kernel

private theorem ok_root_3_0_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.r T3_3.l T4_0.r T5_11.r suffix4097 = some suffix4100 := by decide +kernel

private theorem ok_root_3_0_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.r T3_3.r T4_0.l T5_11.l suffix4100 = some suffix4164 := by decide +kernel

private theorem ok_root_3_0_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.r T3_3.r T4_0.l T5_11.r suffix4164 = some suffix4168 := by decide +kernel

private theorem ok_root_3_0_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.r T3_3.r T4_0.r T5_11.l suffix4168 = some suffix4258 := by decide +kernel

private theorem ok_root_3_0_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.r T3_3.r T4_0.r T5_11.r suffix4258 = some suffix4265 := by decide +kernel

private theorem ok_root_3_0_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_3.v).add T4_0.v).add T5_11.v) T1_2 T2_8 T3_3 T4_0 T5_11 suffix1890 = some suffix4265 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_8 T3_3 T4_0 T5_11 suffix1891 = some suffix4265
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1923)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1904)
            · exact ok_root_3_0_11_b0
            · exact ok_root_3_0_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1912)
            · exact ok_root_3_0_11_b2
            · exact ok_root_3_0_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
            · exact ok_root_3_0_11_b4
            · exact ok_root_3_0_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
            · exact ok_root_3_0_11_b6
            · exact ok_root_3_0_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1924)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1924)
            · exact ok_root_3_0_11_b8
            · exact ok_root_3_0_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1924)
            · exact ok_root_3_0_11_b10
            · exact ok_root_3_0_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1925)
            · exact ok_root_3_0_11_b12
            · exact ok_root_3_0_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
            · exact ok_root_3_0_11_b14
            · exact ok_root_3_0_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
            · exact ok_root_3_0_11_b16
            · exact ok_root_3_0_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3177)
            · exact ok_root_3_0_11_b18
            · exact ok_root_3_0_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3590)
            · exact ok_root_3_0_11_b20
            · exact ok_root_3_0_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3940)
            · exact ok_root_3_0_11_b22
            · exact ok_root_3_0_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4100)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4084)
            · exact ok_root_3_0_11_b24
            · exact ok_root_3_0_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4097)
            · exact ok_root_3_0_11_b26
            · exact ok_root_3_0_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
            · exact ok_root_3_0_11_b28
            · exact ok_root_3_0_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
            · exact ok_root_3_0_11_b30
            · exact ok_root_3_0_11_b31

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1290 = some suffix4265 := by
  have h12 : allH [] run_root_3_0 suffix4265 = some suffix4265 := rfl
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

private theorem ok_root_3_1 : run_root_3 T4_1 suffix4265 = some suffix4297 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix4297 = some suffix4299 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix4299 = some suffix4302 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix4302 = some suffix4304 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix4304 = some suffix4305 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix4305 = some suffix4306 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix4306 = some suffix4306 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix4306 = some suffix4306 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix4306 = some suffix4306 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix4306 = some suffix4309 := by decide +kernel

private noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_3.v).add T4_11.v).add v.v) T1_2 T2_8 T3_3 T4_11 v

private theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix4309 = some suffix4310 := by decide +kernel

private theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix4310 = some suffix4310 := by decide +kernel

private theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix4310 = some suffix4310 := by decide +kernel

private theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix4310 = some suffix4310 := by decide +kernel

private theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix4310 = some suffix4310 := by decide +kernel

private theorem ok_root_3_11_5 : run_root_3_11 T5_5 suffix4310 = some suffix4310 := by decide +kernel

private theorem ok_root_3_11_6 : run_root_3_11 T5_6 suffix4310 = some suffix4310 := by decide +kernel

private theorem ok_root_3_11_7 : run_root_3_11 T5_7 suffix4310 = some suffix4310 := by decide +kernel

private theorem ok_root_3_11_8 : run_root_3_11 T5_8 suffix4310 = some suffix4310 := by decide +kernel

private theorem ok_root_3_11_9 : run_root_3_11 T5_9 suffix4310 = some suffix4312 := by decide +kernel

private theorem ok_root_3_11_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.l T4_11.l T5_10.l suffix4313 = some suffix4314 := by decide +kernel

private theorem ok_root_3_11_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.l T4_11.l T5_10.r suffix4314 = some suffix4315 := by decide +kernel

private theorem ok_root_3_11_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.l T4_11.r T5_10.l suffix4315 = some suffix4316 := by decide +kernel

private theorem ok_root_3_11_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.l T4_11.r T5_10.r suffix4316 = some suffix4324 := by decide +kernel

private theorem ok_root_3_11_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.r T4_11.l T5_10.l suffix4324 = some suffix4324 := by decide +kernel

private theorem ok_root_3_11_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.r T4_11.l T5_10.r suffix4324 = some suffix4324 := by decide +kernel

private theorem ok_root_3_11_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.r T4_11.r T5_10.l suffix4324 = some suffix4324 := by decide +kernel

private theorem ok_root_3_11_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.r T4_11.r T5_10.r suffix4324 = some suffix4325 := by decide +kernel

private theorem ok_root_3_11_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.l T4_11.l T5_10.l suffix4325 = some suffix4325 := by decide +kernel

private theorem ok_root_3_11_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.l T4_11.l T5_10.r suffix4325 = some suffix4325 := by decide +kernel

private theorem ok_root_3_11_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.l T4_11.r T5_10.l suffix4325 = some suffix4325 := by decide +kernel

private theorem ok_root_3_11_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.l T4_11.r T5_10.r suffix4325 = some suffix4326 := by decide +kernel

private theorem ok_root_3_11_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.r T4_11.l T5_10.l suffix4326 = some suffix4326 := by decide +kernel

private theorem ok_root_3_11_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.r T4_11.l T5_10.r suffix4326 = some suffix4326 := by decide +kernel

private theorem ok_root_3_11_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.r T4_11.r T5_10.l suffix4326 = some suffix4326 := by decide +kernel

private theorem ok_root_3_11_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.r T4_11.r T5_10.r suffix4326 = some suffix4326 := by decide +kernel

private theorem ok_root_3_11_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.l T4_11.l T5_10.l suffix4326 = some suffix4330 := by decide +kernel

private theorem ok_root_3_11_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.l T4_11.l T5_10.r suffix4330 = some suffix4344 := by decide +kernel

private theorem ok_root_3_11_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.l T4_11.r T5_10.l suffix4344 = some suffix4360 := by decide +kernel

private theorem ok_root_3_11_10_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_11.r.l T5_10.r.l suffix4361 = some suffix4362 := by decide +kernel

private theorem ok_root_3_11_10_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_11.r.l T5_10.r.r suffix4362 = some suffix4363 := by decide +kernel

private theorem ok_root_3_11_10_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_11.r.r T5_10.r.l suffix4363 = some suffix4364 := by decide +kernel

private theorem ok_root_3_11_10_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_11.r.r T5_10.r.r suffix4364 = some suffix4397 := by decide +kernel

private theorem ok_root_3_11_10_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_11.r.l T5_10.r.l suffix4397 = some suffix4398 := by decide +kernel

private theorem ok_root_3_11_10_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_11.r.l T5_10.r.r suffix4398 = some suffix4399 := by decide +kernel

private theorem ok_root_3_11_10_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_11.r.r T5_10.r.l suffix4399 = some suffix4400 := by decide +kernel

private theorem ok_root_3_11_10_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_11.r.r T5_10.r.r suffix4400 = some suffix4401 := by decide +kernel

private theorem ok_root_3_11_10_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_11.r.l T5_10.r.l suffix4401 = some suffix4402 := by decide +kernel

private theorem ok_root_3_11_10_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_11.r.l T5_10.r.r suffix4402 = some suffix4403 := by decide +kernel

private theorem ok_root_3_11_10_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_11.r.r T5_10.r.l suffix4403 = some suffix4404 := by decide +kernel

private theorem ok_root_3_11_10_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_11.r.r T5_10.r.r suffix4404 = some suffix4405 := by decide +kernel

private theorem ok_root_3_11_10_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_11.r.l T5_10.r.l suffix4405 = some suffix4406 := by decide +kernel

private theorem ok_root_3_11_10_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_11.r.l T5_10.r.r suffix4406 = some suffix4407 := by decide +kernel

private theorem ok_root_3_11_10_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_11.r.r T5_10.r.l suffix4407 = some suffix4408 := by decide +kernel

private theorem ok_root_3_11_10_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_11.r.r T5_10.r.r suffix4408 = some suffix4409 := by decide +kernel

private theorem ok_root_3_11_10_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_11.r.l T5_10.r.l suffix4409 = some suffix4442 := by decide +kernel

private theorem ok_root_3_11_10_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_11.r.l T5_10.r.r suffix4442 = some suffix4475 := by decide +kernel

private theorem ok_root_3_11_10_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_11.r.r T5_10.r.l suffix4475 = some suffix4508 := by decide +kernel

private theorem ok_root_3_11_10_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_11.r.r T5_10.r.r suffix4508 = some suffix4541 := by decide +kernel

private theorem ok_root_3_11_10_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_11.r.l T5_10.r.l suffix4541 = some suffix4542 := by decide +kernel

private theorem ok_root_3_11_10_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_11.r.l T5_10.r.r suffix4542 = some suffix4543 := by decide +kernel

private theorem ok_root_3_11_10_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_11.r.r T5_10.r.l suffix4543 = some suffix4574 := by decide +kernel

private theorem ok_root_3_11_10_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_11.r.r T5_10.r.r suffix4574 = some suffix4607 := by decide +kernel

private theorem ok_root_3_11_10_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_11.r.l T5_10.r.l suffix4607 = some suffix4608 := by decide +kernel

private theorem ok_root_3_11_10_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_11.r.l T5_10.r.r suffix4608 = some suffix4609 := by decide +kernel

private theorem ok_root_3_11_10_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_11.r.r T5_10.r.l suffix4609 = some suffix4641 := by decide +kernel

private theorem ok_root_3_11_10_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_11.r.r T5_10.r.r suffix4641 = some suffix4674 := by decide +kernel

private theorem ok_root_3_11_10_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_11.r.l T5_10.r.l suffix4674 = some suffix4675 := by decide +kernel

private theorem ok_root_3_11_10_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_11.r.l T5_10.r.r suffix4675 = some suffix4676 := by decide +kernel

private theorem ok_root_3_11_10_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_11.r.r T5_10.r.l suffix4676 = some suffix4677 := by decide +kernel

private theorem ok_root_3_11_10_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_11.r.r T5_10.r.r suffix4677 = some suffix4710 := by decide +kernel

private theorem ok_root_3_11_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.l T4_11.r T5_10.r suffix4360 = some suffix4710 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_8.l T3_3.l T4_11.r T5_10.r suffix4361 = some suffix4710
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4409)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4397)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4362)
            · exact ok_root_3_11_10_b19_b0
            · exact ok_root_3_11_10_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4364)
            · exact ok_root_3_11_10_b19_b2
            · exact ok_root_3_11_10_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4398)
            · exact ok_root_3_11_10_b19_b4
            · exact ok_root_3_11_10_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4400)
            · exact ok_root_3_11_10_b19_b6
            · exact ok_root_3_11_10_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4402)
            · exact ok_root_3_11_10_b19_b8
            · exact ok_root_3_11_10_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4404)
            · exact ok_root_3_11_10_b19_b10
            · exact ok_root_3_11_10_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4406)
            · exact ok_root_3_11_10_b19_b12
            · exact ok_root_3_11_10_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4408)
            · exact ok_root_3_11_10_b19_b14
            · exact ok_root_3_11_10_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4607)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4442)
            · exact ok_root_3_11_10_b19_b16
            · exact ok_root_3_11_10_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4508)
            · exact ok_root_3_11_10_b19_b18
            · exact ok_root_3_11_10_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
            · exact ok_root_3_11_10_b19_b20
            · exact ok_root_3_11_10_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4574)
            · exact ok_root_3_11_10_b19_b22
            · exact ok_root_3_11_10_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4674)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4608)
            · exact ok_root_3_11_10_b19_b24
            · exact ok_root_3_11_10_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4641)
            · exact ok_root_3_11_10_b19_b26
            · exact ok_root_3_11_10_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4675)
            · exact ok_root_3_11_10_b19_b28
            · exact ok_root_3_11_10_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4677)
            · exact ok_root_3_11_10_b19_b30
            · exact ok_root_3_11_10_b19_b31

private theorem ok_root_3_11_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.r T4_11.l T5_10.l suffix4710 = some suffix4710 := by decide +kernel

private theorem ok_root_3_11_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.r T4_11.l T5_10.r suffix4710 = some suffix4711 := by decide +kernel

private theorem ok_root_3_11_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.r T4_11.r T5_10.l suffix4711 = some suffix4712 := by decide +kernel

private theorem ok_root_3_11_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.r T4_11.r T5_10.r suffix4712 = some suffix4724 := by decide +kernel

private theorem ok_root_3_11_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.l T4_11.l T5_10.l suffix4724 = some suffix4725 := by decide +kernel

private theorem ok_root_3_11_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.l T4_11.l T5_10.r suffix4725 = some suffix4726 := by decide +kernel

private theorem ok_root_3_11_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.l T4_11.r T5_10.l suffix4726 = some suffix4727 := by decide +kernel

private theorem ok_root_3_11_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.l T4_11.r T5_10.r suffix4727 = some suffix4739 := by decide +kernel

private theorem ok_root_3_11_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.r T4_11.l T5_10.l suffix4739 = some suffix4739 := by decide +kernel

private theorem ok_root_3_11_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.r T4_11.l T5_10.r suffix4739 = some suffix4739 := by decide +kernel

private theorem ok_root_3_11_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.r T4_11.r T5_10.l suffix4739 = some suffix4740 := by decide +kernel

private theorem ok_root_3_11_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.r T4_11.r T5_10.r suffix4740 = some suffix4741 := by decide +kernel

private theorem ok_root_3_11_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_3.v).add T4_11.v).add T5_10.v) T1_2 T2_8 T3_3 T4_11 T5_10 suffix4312 = some suffix4741 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_8 T3_3 T4_11 T5_10 suffix4313 = some suffix4741
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4325)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4314)
            · exact ok_root_3_11_10_b0
            · exact ok_root_3_11_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4316)
            · exact ok_root_3_11_10_b2
            · exact ok_root_3_11_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4324)
            · exact ok_root_3_11_10_b4
            · exact ok_root_3_11_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4324)
            · exact ok_root_3_11_10_b6
            · exact ok_root_3_11_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4325)
            · exact ok_root_3_11_10_b8
            · exact ok_root_3_11_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4325)
            · exact ok_root_3_11_10_b10
            · exact ok_root_3_11_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
            · exact ok_root_3_11_10_b12
            · exact ok_root_3_11_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
            · exact ok_root_3_11_10_b14
            · exact ok_root_3_11_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4724)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4330)
            · exact ok_root_3_11_10_b16
            · exact ok_root_3_11_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4360)
            · exact ok_root_3_11_10_b18
            · exact ok_root_3_11_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
            · exact ok_root_3_11_10_b20
            · exact ok_root_3_11_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4712)
            · exact ok_root_3_11_10_b22
            · exact ok_root_3_11_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4725)
            · exact ok_root_3_11_10_b24
            · exact ok_root_3_11_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4727)
            · exact ok_root_3_11_10_b26
            · exact ok_root_3_11_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4739)
            · exact ok_root_3_11_10_b28
            · exact ok_root_3_11_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4740)
            · exact ok_root_3_11_10_b30
            · exact ok_root_3_11_10_b31

private theorem ok_root_3_11_11 : run_root_3_11 T5_11 suffix4741 = some suffix4892 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix4309 = some suffix4892 := by
  have h12 : allH [] run_root_3_11 suffix4892 = some suffix4892 := rfl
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

private theorem ok_root_3 : run_root T3_3 suffix1290 = some suffix4892 := by
  have h12 : allH [] run_root_3 suffix4892 = some suffix4892 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix4892 = some suffix4953 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix4953 = some suffix4975 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4975 = some suffix4994 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4994 = some suffix5084 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix5084 = some suffix5113 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix5113 = some suffix5160 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix5160 = some suffix5321 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix5321 = some suffix5345 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_8.v) T1_2 T2_8 L3 L4 L5 suffix0 = some suffix5345 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_08

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_2_8 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_8 L3 L4 L5 hs_2_8 = true := by
  rw [Replay02_08.original]
  exact Replay02_08.checked
#print axioms sub2_2_8
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_2_8 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
