import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell04_08
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_8.v).add v.v) T1_4 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix1 = some suffix5 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix5 = some suffix21 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix21 = some suffix53 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix53 = some suffix68 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix68 = some suffix78 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix78 = some suffix89 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix89 = some suffix110 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_8.v).add T3_8.v).add v.v) T1_4 T2_8 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix110 = some suffix112 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix112 = some suffix112 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix112 = some suffix112 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix112 = some suffix112 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix112 = some suffix114 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix114 = some suffix124 := by decide +kernel

private noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_8.v).add T4_7.v).add v.v) T1_4 T2_8 T3_8 T4_7 v

private theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix124 = some suffix124 := by decide +kernel

private theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix124 = some suffix124 := by decide +kernel

private theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix124 = some suffix124 := by decide +kernel

private theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix124 = some suffix128 := by decide +kernel

private theorem ok_root_8_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_8.l T4_7.l T5_4.l suffix129 = some suffix130 := by decide +kernel

private theorem ok_root_8_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_8.l T4_7.l T5_4.r suffix130 = some suffix131 := by decide +kernel

private theorem ok_root_8_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_8.l T4_7.r T5_4.l suffix131 = some suffix131 := by decide +kernel

private theorem ok_root_8_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_8.l T4_7.r T5_4.r suffix131 = some suffix132 := by decide +kernel

private theorem ok_root_8_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_8.r T4_7.l T5_4.l suffix132 = some suffix133 := by decide +kernel

private theorem ok_root_8_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_8.r T4_7.l T5_4.r suffix133 = some suffix134 := by decide +kernel

private theorem ok_root_8_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_8.r T4_7.r T5_4.l suffix134 = some suffix135 := by decide +kernel

private theorem ok_root_8_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_8.r T4_7.r T5_4.r suffix135 = some suffix136 := by decide +kernel

private theorem ok_root_8_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_8.l T4_7.l T5_4.l suffix136 = some suffix136 := by decide +kernel

private theorem ok_root_8_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_8.l T4_7.l T5_4.r suffix136 = some suffix136 := by decide +kernel

private theorem ok_root_8_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_8.l T4_7.r T5_4.l suffix136 = some suffix136 := by decide +kernel

private theorem ok_root_8_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_8.l T4_7.r T5_4.r suffix136 = some suffix136 := by decide +kernel

private theorem ok_root_8_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_8.r T4_7.l T5_4.l suffix136 = some suffix136 := by decide +kernel

private theorem ok_root_8_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_8.r T4_7.l T5_4.r suffix136 = some suffix136 := by decide +kernel

private theorem ok_root_8_7_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_8.r T4_7.r T5_4.l suffix136 = some suffix136 := by decide +kernel

private theorem ok_root_8_7_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_8.r T4_7.r T5_4.r suffix136 = some suffix136 := by decide +kernel

private theorem ok_root_8_7_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_8.l T4_7.l T5_4.l suffix136 = some suffix144 := by decide +kernel

private theorem ok_root_8_7_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.l T3_8.l T4_7.l T5_4.r suffix144 = some suffix157 := by decide +kernel

private theorem ok_root_8_7_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_8.l T4_7.r T5_4.l suffix157 = some suffix160 := by decide +kernel

private theorem ok_root_8_7_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.l T3_8.l T4_7.r T5_4.r suffix160 = some suffix173 := by decide +kernel

private theorem ok_root_8_7_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_8.r T4_7.l T5_4.l suffix173 = some suffix190 := by decide +kernel

private theorem ok_root_8_7_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.l T3_8.r T4_7.l T5_4.r suffix190 = some suffix305 := by decide +kernel

private theorem ok_root_8_7_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_8.r T4_7.r T5_4.l suffix305 = some suffix321 := by decide +kernel

private theorem ok_root_8_7_4_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.l suffix322 = some suffix323 := by decide +kernel

private theorem ok_root_8_7_4_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.r suffix323 = some suffix324 := by decide +kernel

private theorem ok_root_8_7_4_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.l suffix324 = some suffix325 := by decide +kernel

private theorem ok_root_8_7_4_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.r suffix325 = some suffix326 := by decide +kernel

private theorem ok_root_8_7_4_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.l suffix326 = some suffix327 := by decide +kernel

private theorem ok_root_8_7_4_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.r suffix327 = some suffix328 := by decide +kernel

private theorem ok_root_8_7_4_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.l suffix328 = some suffix329 := by decide +kernel

private theorem ok_root_8_7_4_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.r suffix329 = some suffix330 := by decide +kernel

private theorem ok_root_8_7_4_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.l suffix330 = some suffix331 := by decide +kernel

private theorem ok_root_8_7_4_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.r suffix331 = some suffix332 := by decide +kernel

private theorem ok_root_8_7_4_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.l suffix332 = some suffix332 := by decide +kernel

private theorem ok_root_8_7_4_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.r suffix332 = some suffix333 := by decide +kernel

private theorem ok_root_8_7_4_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.l suffix333 = some suffix334 := by decide +kernel

private theorem ok_root_8_7_4_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.r suffix334 = some suffix335 := by decide +kernel

private theorem ok_root_8_7_4_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.l suffix335 = some suffix336 := by decide +kernel

private theorem ok_root_8_7_4_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.r suffix336 = some suffix337 := by decide +kernel

private theorem ok_root_8_7_4_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.l suffix337 = some suffix370 := by decide +kernel

private theorem ok_root_8_7_4_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.r suffix370 = some suffix403 := by decide +kernel

private theorem ok_root_8_7_4_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.l suffix403 = some suffix434 := by decide +kernel

private theorem ok_root_8_7_4_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.r suffix434 = some suffix467 := by decide +kernel

private theorem ok_root_8_7_4_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.l suffix467 = some suffix500 := by decide +kernel

private theorem ok_root_8_7_4_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.r suffix500 = some suffix533 := by decide +kernel

private theorem ok_root_8_7_4_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.l suffix533 = some suffix566 := by decide +kernel

private theorem ok_root_8_7_4_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.r suffix566 = some suffix599 := by decide +kernel

private theorem ok_root_8_7_4_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.l suffix599 = some suffix600 := by decide +kernel

private theorem ok_root_8_7_4_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.r suffix600 = some suffix601 := by decide +kernel

private theorem ok_root_8_7_4_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.l suffix601 = some suffix602 := by decide +kernel

private theorem ok_root_8_7_4_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.r suffix602 = some suffix603 := by decide +kernel

private theorem ok_root_8_7_4_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.l suffix603 = some suffix604 := by decide +kernel

private theorem ok_root_8_7_4_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.r suffix604 = some suffix633 := by decide +kernel

private theorem ok_root_8_7_4_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.l suffix633 = some suffix634 := by decide +kernel

private theorem ok_root_8_7_4_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.r suffix634 = some suffix667 := by decide +kernel

private theorem ok_root_8_7_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.l T3_8.r T4_7.r T5_4.r suffix321 = some suffix667 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_8.l T3_8.r T4_7.r T5_4.r suffix322 = some suffix667
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix337)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix330)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix323)
            · exact ok_root_8_7_4_b23_b0
            · exact ok_root_8_7_4_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
            · exact ok_root_8_7_4_b23_b2
            · exact ok_root_8_7_4_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix327)
            · exact ok_root_8_7_4_b23_b4
            · exact ok_root_8_7_4_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix329)
            · exact ok_root_8_7_4_b23_b6
            · exact ok_root_8_7_4_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
            · exact ok_root_8_7_4_b23_b8
            · exact ok_root_8_7_4_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
            · exact ok_root_8_7_4_b23_b10
            · exact ok_root_8_7_4_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix334)
            · exact ok_root_8_7_4_b23_b12
            · exact ok_root_8_7_4_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_8_7_4_b23_b14
            · exact ok_root_8_7_4_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix467)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix370)
            · exact ok_root_8_7_4_b23_b16
            · exact ok_root_8_7_4_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix434)
            · exact ok_root_8_7_4_b23_b18
            · exact ok_root_8_7_4_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
            · exact ok_root_8_7_4_b23_b20
            · exact ok_root_8_7_4_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix566)
            · exact ok_root_8_7_4_b23_b22
            · exact ok_root_8_7_4_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix600)
            · exact ok_root_8_7_4_b23_b24
            · exact ok_root_8_7_4_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
            · exact ok_root_8_7_4_b23_b26
            · exact ok_root_8_7_4_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
            · exact ok_root_8_7_4_b23_b28
            · exact ok_root_8_7_4_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
            · exact ok_root_8_7_4_b23_b30
            · exact ok_root_8_7_4_b23_b31

private theorem ok_root_8_7_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_8.l T4_7.l T5_4.l suffix667 = some suffix667 := by decide +kernel

private theorem ok_root_8_7_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_8.l T4_7.l T5_4.r suffix667 = some suffix668 := by decide +kernel

private theorem ok_root_8_7_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_8.l T4_7.r T5_4.l suffix668 = some suffix668 := by decide +kernel

private theorem ok_root_8_7_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_8.l T4_7.r T5_4.r suffix668 = some suffix668 := by decide +kernel

private theorem ok_root_8_7_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_8.r T4_7.l T5_4.l suffix668 = some suffix669 := by decide +kernel

private theorem ok_root_8_7_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_8.r T4_7.l T5_4.r suffix669 = some suffix670 := by decide +kernel

private theorem ok_root_8_7_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_8.r T4_7.r T5_4.l suffix670 = some suffix671 := by decide +kernel

private theorem ok_root_8_7_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_8.r T4_7.r T5_4.r suffix671 = some suffix676 := by decide +kernel

private theorem ok_root_8_7_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_8.v).add T4_7.v).add T5_4.v) T1_4 T2_8 T3_8 T4_7 T5_4 suffix128 = some suffix676 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_8 T3_8 T4_7 T5_4 suffix129 = some suffix676
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix130)
            · exact ok_root_8_7_4_b0
            · exact ok_root_8_7_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix131)
            · exact ok_root_8_7_4_b2
            · exact ok_root_8_7_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix133)
            · exact ok_root_8_7_4_b4
            · exact ok_root_8_7_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix135)
            · exact ok_root_8_7_4_b6
            · exact ok_root_8_7_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
            · exact ok_root_8_7_4_b8
            · exact ok_root_8_7_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
            · exact ok_root_8_7_4_b10
            · exact ok_root_8_7_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
            · exact ok_root_8_7_4_b12
            · exact ok_root_8_7_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
            · exact ok_root_8_7_4_b14
            · exact ok_root_8_7_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix173)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix144)
            · exact ok_root_8_7_4_b16
            · exact ok_root_8_7_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix160)
            · exact ok_root_8_7_4_b18
            · exact ok_root_8_7_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix190)
            · exact ok_root_8_7_4_b20
            · exact ok_root_8_7_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix321)
            · exact ok_root_8_7_4_b22
            · exact ok_root_8_7_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_8_7_4_b24
            · exact ok_root_8_7_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
            · exact ok_root_8_7_4_b26
            · exact ok_root_8_7_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_8_7_4_b28
            · exact ok_root_8_7_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix671)
            · exact ok_root_8_7_4_b30
            · exact ok_root_8_7_4_b31

private theorem ok_root_8_7_5 : run_root_8_7 T5_5 suffix676 = some suffix827 := by decide +kernel

private theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix827 = some suffix828 := by decide +kernel

private theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix828 = some suffix828 := by decide +kernel

private theorem ok_root_8_7_8 : run_root_8_7 T5_8 suffix828 = some suffix828 := by decide +kernel

private theorem ok_root_8_7_9 : run_root_8_7 T5_9 suffix828 = some suffix828 := by decide +kernel

private theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix828 = some suffix828 := by decide +kernel

private theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix828 = some suffix828 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix124 = some suffix828 := by
  have h12 : allH [] run_root_8_7 suffix828 = some suffix828 := rfl
  have h11 := prepend (f := run_root_8_7) ok_root_8_7_11 h12
  have h10 := prepend (f := run_root_8_7) ok_root_8_7_10 h11
  have h9 := prepend (f := run_root_8_7) ok_root_8_7_9 h10
  have h8 := prepend (f := run_root_8_7) ok_root_8_7_8 h9
  have h7 := prepend (f := run_root_8_7) ok_root_8_7_7 h8
  have h6 := prepend (f := run_root_8_7) ok_root_8_7_6 h7
  have h5 := prepend (f := run_root_8_7) ok_root_8_7_5 h6
  have h4 := prepend (f := run_root_8_7) ok_root_8_7_4 h5
  have h3 := prepend (f := run_root_8_7) ok_root_8_7_3 h4
  have h2 := prepend (f := run_root_8_7) ok_root_8_7_2 h3
  have h1 := prepend (f := run_root_8_7) ok_root_8_7_1 h2
  have h0 := prepend (f := run_root_8_7) ok_root_8_7_0 h1
  exact h0

private noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_8.v).add T4_8.v).add v.v) T1_4 T2_8 T3_8 T4_8 v

private theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix828 = some suffix828 := by decide +kernel

private theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix828 = some suffix828 := by decide +kernel

private theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix828 = some suffix828 := by decide +kernel

private theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix828 = some suffix828 := by decide +kernel

private theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix828 = some suffix946 := by decide +kernel

private theorem ok_root_8_8_5 : run_root_8_8 T5_5 suffix946 = some suffix1130 := by decide +kernel

private theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix1130 = some suffix1132 := by decide +kernel

private theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix1132 = some suffix1132 := by decide +kernel

private theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix1132 = some suffix1132 := by decide +kernel

private theorem ok_root_8_8_9 : run_root_8_8 T5_9 suffix1132 = some suffix1132 := by decide +kernel

private theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix1132 = some suffix1132 := by decide +kernel

private theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix1132 = some suffix1132 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix828 = some suffix1132 := by
  have h12 : allH [] run_root_8_8 suffix1132 = some suffix1132 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

private theorem ok_root_8_9 : run_root_8 T4_9 suffix1132 = some suffix1134 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix1134 = some suffix1134 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix1134 = some suffix1134 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix110 = some suffix1134 := by
  have h12 : allH [] run_root_8 suffix1134 = some suffix1134 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_8.v).add T3_9.v).add v.v) T1_4 T2_8 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix1134 = some suffix1134 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix1134 = some suffix1134 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix1134 = some suffix1134 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix1134 = some suffix1134 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix1134 = some suffix1134 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix1134 = some suffix1134 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix1134 = some suffix1136 := by decide +kernel

private noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_9.v).add T4_7.v).add v.v) T1_4 T2_8 T3_9 T4_7 v

private theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix1136 = some suffix1137 := by decide +kernel

private theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix1137 = some suffix1138 := by decide +kernel

private theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix1138 = some suffix1139 := by decide +kernel

private theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix1139 = some suffix1142 := by decide +kernel

private theorem ok_root_9_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.l T4_7.l T5_4.l suffix1143 = some suffix1143 := by decide +kernel

private theorem ok_root_9_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.l T4_7.l T5_4.r suffix1143 = some suffix1143 := by decide +kernel

private theorem ok_root_9_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.l T4_7.r T5_4.l suffix1143 = some suffix1144 := by decide +kernel

private theorem ok_root_9_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.l T4_7.r T5_4.r suffix1144 = some suffix1145 := by decide +kernel

private theorem ok_root_9_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.r T4_7.l T5_4.l suffix1145 = some suffix1145 := by decide +kernel

private theorem ok_root_9_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.r T4_7.l T5_4.r suffix1145 = some suffix1145 := by decide +kernel

private theorem ok_root_9_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.r T4_7.r T5_4.l suffix1145 = some suffix1145 := by decide +kernel

private theorem ok_root_9_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.r T4_7.r T5_4.r suffix1145 = some suffix1146 := by decide +kernel

private theorem ok_root_9_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.l T4_7.l T5_4.l suffix1146 = some suffix1146 := by decide +kernel

private theorem ok_root_9_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.l T4_7.l T5_4.r suffix1146 = some suffix1146 := by decide +kernel

private theorem ok_root_9_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.l T4_7.r T5_4.l suffix1146 = some suffix1146 := by decide +kernel

private theorem ok_root_9_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.l T4_7.r T5_4.r suffix1146 = some suffix1146 := by decide +kernel

private theorem ok_root_9_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.r T4_7.l T5_4.l suffix1146 = some suffix1146 := by decide +kernel

private theorem ok_root_9_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.r T4_7.l T5_4.r suffix1146 = some suffix1146 := by decide +kernel

private theorem ok_root_9_7_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.r T4_7.r T5_4.l suffix1146 = some suffix1146 := by decide +kernel

private theorem ok_root_9_7_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.r T4_7.r T5_4.r suffix1146 = some suffix1146 := by decide +kernel

private theorem ok_root_9_7_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.l T4_7.l T5_4.l suffix1146 = some suffix1147 := by decide +kernel

private theorem ok_root_9_7_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.l T4_7.l T5_4.r suffix1147 = some suffix1157 := by decide +kernel

private theorem ok_root_9_7_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.l T4_7.r T5_4.l suffix1157 = some suffix1172 := by decide +kernel

private theorem ok_root_9_7_4_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.l suffix1173 = some suffix1174 := by decide +kernel

private theorem ok_root_9_7_4_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.r suffix1174 = some suffix1175 := by decide +kernel

private theorem ok_root_9_7_4_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.l suffix1175 = some suffix1176 := by decide +kernel

private theorem ok_root_9_7_4_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.r suffix1176 = some suffix1177 := by decide +kernel

private theorem ok_root_9_7_4_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.l suffix1177 = some suffix1178 := by decide +kernel

private theorem ok_root_9_7_4_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.r suffix1178 = some suffix1179 := by decide +kernel

private theorem ok_root_9_7_4_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.l suffix1179 = some suffix1180 := by decide +kernel

private theorem ok_root_9_7_4_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.r suffix1180 = some suffix1181 := by decide +kernel

private theorem ok_root_9_7_4_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.l suffix1181 = some suffix1182 := by decide +kernel

private theorem ok_root_9_7_4_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.r suffix1182 = some suffix1183 := by decide +kernel

private theorem ok_root_9_7_4_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.l suffix1183 = some suffix1184 := by decide +kernel

private theorem ok_root_9_7_4_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.r suffix1184 = some suffix1185 := by decide +kernel

private theorem ok_root_9_7_4_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.l suffix1185 = some suffix1186 := by decide +kernel

private theorem ok_root_9_7_4_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.r suffix1186 = some suffix1187 := by decide +kernel

private theorem ok_root_9_7_4_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.l suffix1187 = some suffix1188 := by decide +kernel

private theorem ok_root_9_7_4_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.r suffix1188 = some suffix1189 := by decide +kernel

private theorem ok_root_9_7_4_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.l suffix1189 = some suffix1222 := by decide +kernel

private theorem ok_root_9_7_4_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.r suffix1222 = some suffix1255 := by decide +kernel

private theorem ok_root_9_7_4_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.l suffix1255 = some suffix1288 := by decide +kernel

private theorem ok_root_9_7_4_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.r suffix1288 = some suffix1321 := by decide +kernel

private theorem ok_root_9_7_4_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.l suffix1321 = some suffix1322 := by decide +kernel

private theorem ok_root_9_7_4_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.r suffix1322 = some suffix1323 := by decide +kernel

private theorem ok_root_9_7_4_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.l suffix1323 = some suffix1324 := by decide +kernel

private theorem ok_root_9_7_4_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.r suffix1324 = some suffix1357 := by decide +kernel

private theorem ok_root_9_7_4_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.l suffix1357 = some suffix1382 := by decide +kernel

private theorem ok_root_9_7_4_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.r suffix1382 = some suffix1411 := by decide +kernel

private theorem ok_root_9_7_4_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.l suffix1411 = some suffix1443 := by decide +kernel

private theorem ok_root_9_7_4_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.r suffix1443 = some suffix1476 := by decide +kernel

private theorem ok_root_9_7_4_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.l suffix1476 = some suffix1477 := by decide +kernel

private theorem ok_root_9_7_4_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.r suffix1477 = some suffix1478 := by decide +kernel

private theorem ok_root_9_7_4_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.l suffix1478 = some suffix1479 := by decide +kernel

private theorem ok_root_9_7_4_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.r suffix1479 = some suffix1511 := by decide +kernel

private theorem ok_root_9_7_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.l T4_7.r T5_4.r suffix1172 = some suffix1511 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_8.l T3_9.l T4_7.r T5_4.r suffix1173 = some suffix1511
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1189)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
            · exact ok_root_9_7_4_b19_b0
            · exact ok_root_9_7_4_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1176)
            · exact ok_root_9_7_4_b19_b2
            · exact ok_root_9_7_4_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
            · exact ok_root_9_7_4_b19_b4
            · exact ok_root_9_7_4_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1180)
            · exact ok_root_9_7_4_b19_b6
            · exact ok_root_9_7_4_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1182)
            · exact ok_root_9_7_4_b19_b8
            · exact ok_root_9_7_4_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1184)
            · exact ok_root_9_7_4_b19_b10
            · exact ok_root_9_7_4_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1186)
            · exact ok_root_9_7_4_b19_b12
            · exact ok_root_9_7_4_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_9_7_4_b19_b14
            · exact ok_root_9_7_4_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_9_7_4_b19_b16
            · exact ok_root_9_7_4_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
            · exact ok_root_9_7_4_b19_b18
            · exact ok_root_9_7_4_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
            · exact ok_root_9_7_4_b19_b20
            · exact ok_root_9_7_4_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1324)
            · exact ok_root_9_7_4_b19_b22
            · exact ok_root_9_7_4_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1476)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1382)
            · exact ok_root_9_7_4_b19_b24
            · exact ok_root_9_7_4_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
            · exact ok_root_9_7_4_b19_b26
            · exact ok_root_9_7_4_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1477)
            · exact ok_root_9_7_4_b19_b28
            · exact ok_root_9_7_4_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1479)
            · exact ok_root_9_7_4_b19_b30
            · exact ok_root_9_7_4_b19_b31

private theorem ok_root_9_7_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.r T4_7.l T5_4.l suffix1511 = some suffix1511 := by decide +kernel

private theorem ok_root_9_7_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.r T4_7.l T5_4.r suffix1511 = some suffix1512 := by decide +kernel

private theorem ok_root_9_7_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.r T4_7.r T5_4.l suffix1512 = some suffix1513 := by decide +kernel

private theorem ok_root_9_7_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.r T4_7.r T5_4.r suffix1513 = some suffix1524 := by decide +kernel

private theorem ok_root_9_7_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.l T4_7.l T5_4.l suffix1524 = some suffix1525 := by decide +kernel

private theorem ok_root_9_7_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.l T4_7.l T5_4.r suffix1525 = some suffix1526 := by decide +kernel

private theorem ok_root_9_7_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.l T4_7.r T5_4.l suffix1526 = some suffix1527 := by decide +kernel

private theorem ok_root_9_7_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.l T4_7.r T5_4.r suffix1527 = some suffix1537 := by decide +kernel

private theorem ok_root_9_7_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.r T4_7.l T5_4.l suffix1537 = some suffix1537 := by decide +kernel

private theorem ok_root_9_7_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.r T4_7.l T5_4.r suffix1537 = some suffix1537 := by decide +kernel

private theorem ok_root_9_7_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.r T4_7.r T5_4.l suffix1537 = some suffix1538 := by decide +kernel

private theorem ok_root_9_7_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.r T4_7.r T5_4.r suffix1538 = some suffix1541 := by decide +kernel

private theorem ok_root_9_7_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_9.v).add T4_7.v).add T5_4.v) T1_4 T2_8 T3_9 T4_7 T5_4 suffix1142 = some suffix1541 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_8 T3_9 T4_7 T5_4 suffix1143 = some suffix1541
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
            · exact ok_root_9_7_4_b0
            · exact ok_root_9_7_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
            · exact ok_root_9_7_4_b2
            · exact ok_root_9_7_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
            · exact ok_root_9_7_4_b4
            · exact ok_root_9_7_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
            · exact ok_root_9_7_4_b6
            · exact ok_root_9_7_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
            · exact ok_root_9_7_4_b8
            · exact ok_root_9_7_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
            · exact ok_root_9_7_4_b10
            · exact ok_root_9_7_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
            · exact ok_root_9_7_4_b12
            · exact ok_root_9_7_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
            · exact ok_root_9_7_4_b14
            · exact ok_root_9_7_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1524)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1511)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1147)
            · exact ok_root_9_7_4_b16
            · exact ok_root_9_7_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1172)
            · exact ok_root_9_7_4_b18
            · exact ok_root_9_7_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1511)
            · exact ok_root_9_7_4_b20
            · exact ok_root_9_7_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1513)
            · exact ok_root_9_7_4_b22
            · exact ok_root_9_7_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1525)
            · exact ok_root_9_7_4_b24
            · exact ok_root_9_7_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1527)
            · exact ok_root_9_7_4_b26
            · exact ok_root_9_7_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
            · exact ok_root_9_7_4_b28
            · exact ok_root_9_7_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1538)
            · exact ok_root_9_7_4_b30
            · exact ok_root_9_7_4_b31

private theorem ok_root_9_7_5 : run_root_9_7 T5_5 suffix1541 = some suffix1749 := by decide +kernel

private theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix1749 = some suffix1750 := by decide +kernel

private theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix1750 = some suffix1750 := by decide +kernel

private theorem ok_root_9_7_8 : run_root_9_7 T5_8 suffix1750 = some suffix1750 := by decide +kernel

private theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix1750 = some suffix1750 := by decide +kernel

private theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix1750 = some suffix1750 := by decide +kernel

private theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix1750 = some suffix1750 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix1136 = some suffix1750 := by
  have h12 : allH [] run_root_9_7 suffix1750 = some suffix1750 := rfl
  have h11 := prepend (f := run_root_9_7) ok_root_9_7_11 h12
  have h10 := prepend (f := run_root_9_7) ok_root_9_7_10 h11
  have h9 := prepend (f := run_root_9_7) ok_root_9_7_9 h10
  have h8 := prepend (f := run_root_9_7) ok_root_9_7_8 h9
  have h7 := prepend (f := run_root_9_7) ok_root_9_7_7 h8
  have h6 := prepend (f := run_root_9_7) ok_root_9_7_6 h7
  have h5 := prepend (f := run_root_9_7) ok_root_9_7_5 h6
  have h4 := prepend (f := run_root_9_7) ok_root_9_7_4 h5
  have h3 := prepend (f := run_root_9_7) ok_root_9_7_3 h4
  have h2 := prepend (f := run_root_9_7) ok_root_9_7_2 h3
  have h1 := prepend (f := run_root_9_7) ok_root_9_7_1 h2
  have h0 := prepend (f := run_root_9_7) ok_root_9_7_0 h1
  exact h0

private noncomputable def run_root_9_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_9.v).add T4_8.v).add v.v) T1_4 T2_8 T3_9 T4_8 v

private theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix1750 = some suffix1750 := by decide +kernel

private theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix1750 = some suffix1750 := by decide +kernel

private theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix1750 = some suffix1750 := by decide +kernel

private theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix1750 = some suffix1751 := by decide +kernel

private theorem ok_root_9_8_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.l T4_8.l T5_4.l suffix1752 = some suffix1753 := by decide +kernel

private theorem ok_root_9_8_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.l T4_8.l T5_4.r suffix1753 = some suffix1754 := by decide +kernel

private theorem ok_root_9_8_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.l T4_8.r T5_4.l suffix1754 = some suffix1754 := by decide +kernel

private theorem ok_root_9_8_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.l T4_8.r T5_4.r suffix1754 = some suffix1755 := by decide +kernel

private theorem ok_root_9_8_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.r T4_8.l T5_4.l suffix1755 = some suffix1755 := by decide +kernel

private theorem ok_root_9_8_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.r T4_8.l T5_4.r suffix1755 = some suffix1756 := by decide +kernel

private theorem ok_root_9_8_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_9.r T4_8.r T5_4.l suffix1756 = some suffix1756 := by decide +kernel

private theorem ok_root_9_8_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_9.r T4_8.r T5_4.r suffix1756 = some suffix1757 := by decide +kernel

private theorem ok_root_9_8_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.l T4_8.l T5_4.l suffix1757 = some suffix1757 := by decide +kernel

private theorem ok_root_9_8_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.l T4_8.l T5_4.r suffix1757 = some suffix1757 := by decide +kernel

private theorem ok_root_9_8_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.l T4_8.r T5_4.l suffix1757 = some suffix1757 := by decide +kernel

private theorem ok_root_9_8_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.l T4_8.r T5_4.r suffix1757 = some suffix1757 := by decide +kernel

private theorem ok_root_9_8_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.r T4_8.l T5_4.l suffix1757 = some suffix1757 := by decide +kernel

private theorem ok_root_9_8_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.r T4_8.l T5_4.r suffix1757 = some suffix1757 := by decide +kernel

private theorem ok_root_9_8_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_9.r T4_8.r T5_4.l suffix1757 = some suffix1757 := by decide +kernel

private theorem ok_root_9_8_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_9.r T4_8.r T5_4.r suffix1757 = some suffix1757 := by decide +kernel

private theorem ok_root_9_8_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.l T4_8.l T5_4.l suffix1757 = some suffix1758 := by decide +kernel

private theorem ok_root_9_8_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.l suffix1759 = some suffix1760 := by decide +kernel

private theorem ok_root_9_8_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.r suffix1760 = some suffix1793 := by decide +kernel

private theorem ok_root_9_8_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.l suffix1793 = some suffix1794 := by decide +kernel

private theorem ok_root_9_8_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.r suffix1794 = some suffix1795 := by decide +kernel

private theorem ok_root_9_8_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.l suffix1795 = some suffix1796 := by decide +kernel

private theorem ok_root_9_8_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.r suffix1796 = some suffix1797 := by decide +kernel

private theorem ok_root_9_8_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.l suffix1797 = some suffix1798 := by decide +kernel

private theorem ok_root_9_8_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.r suffix1798 = some suffix1799 := by decide +kernel

private theorem ok_root_9_8_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.l suffix1799 = some suffix1800 := by decide +kernel

private theorem ok_root_9_8_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.r suffix1800 = some suffix1801 := by decide +kernel

private theorem ok_root_9_8_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.l suffix1801 = some suffix1801 := by decide +kernel

private theorem ok_root_9_8_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.r suffix1801 = some suffix1802 := by decide +kernel

private theorem ok_root_9_8_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.l suffix1802 = some suffix1803 := by decide +kernel

private theorem ok_root_9_8_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.r suffix1803 = some suffix1804 := by decide +kernel

private theorem ok_root_9_8_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.l suffix1804 = some suffix1805 := by decide +kernel

private theorem ok_root_9_8_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.r suffix1805 = some suffix1806 := by decide +kernel

private theorem ok_root_9_8_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.l suffix1806 = some suffix1839 := by decide +kernel

private theorem ok_root_9_8_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.r suffix1839 = some suffix1872 := by decide +kernel

private theorem ok_root_9_8_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.l suffix1872 = some suffix1873 := by decide +kernel

private theorem ok_root_9_8_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.r suffix1873 = some suffix1906 := by decide +kernel

private theorem ok_root_9_8_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.l suffix1906 = some suffix1907 := by decide +kernel

private theorem ok_root_9_8_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.r suffix1907 = some suffix1940 := by decide +kernel

private theorem ok_root_9_8_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.l suffix1940 = some suffix1941 := by decide +kernel

private theorem ok_root_9_8_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.r suffix1941 = some suffix1974 := by decide +kernel

private theorem ok_root_9_8_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.l suffix1974 = some suffix1975 := by decide +kernel

private theorem ok_root_9_8_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.r suffix1975 = some suffix2008 := by decide +kernel

private theorem ok_root_9_8_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.l suffix2008 = some suffix2009 := by decide +kernel

private theorem ok_root_9_8_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.r suffix2009 = some suffix2038 := by decide +kernel

private theorem ok_root_9_8_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.l suffix2038 = some suffix2039 := by decide +kernel

private theorem ok_root_9_8_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.r suffix2039 = some suffix2072 := by decide +kernel

private theorem ok_root_9_8_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.l suffix2072 = some suffix2073 := by decide +kernel

private theorem ok_root_9_8_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.r suffix2073 = some suffix2106 := by decide +kernel

private theorem ok_root_9_8_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.l T4_8.l T5_4.r suffix1758 = some suffix2106 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_8.l T3_9.l T4_8.l T5_4.r suffix1759 = some suffix2106
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1760)
            · exact ok_root_9_8_4_b17_b0
            · exact ok_root_9_8_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
            · exact ok_root_9_8_4_b17_b2
            · exact ok_root_9_8_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1796)
            · exact ok_root_9_8_4_b17_b4
            · exact ok_root_9_8_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
            · exact ok_root_9_8_4_b17_b6
            · exact ok_root_9_8_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1802)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
            · exact ok_root_9_8_4_b17_b8
            · exact ok_root_9_8_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
            · exact ok_root_9_8_4_b17_b10
            · exact ok_root_9_8_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1803)
            · exact ok_root_9_8_4_b17_b12
            · exact ok_root_9_8_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1805)
            · exact ok_root_9_8_4_b17_b14
            · exact ok_root_9_8_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1974)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1839)
            · exact ok_root_9_8_4_b17_b16
            · exact ok_root_9_8_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1873)
            · exact ok_root_9_8_4_b17_b18
            · exact ok_root_9_8_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1907)
            · exact ok_root_9_8_4_b17_b20
            · exact ok_root_9_8_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
            · exact ok_root_9_8_4_b17_b22
            · exact ok_root_9_8_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
            · exact ok_root_9_8_4_b17_b24
            · exact ok_root_9_8_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2009)
            · exact ok_root_9_8_4_b17_b26
            · exact ok_root_9_8_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2039)
            · exact ok_root_9_8_4_b17_b28
            · exact ok_root_9_8_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2073)
            · exact ok_root_9_8_4_b17_b30
            · exact ok_root_9_8_4_b17_b31

private theorem ok_root_9_8_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.l T4_8.r T5_4.l suffix2106 = some suffix2106 := by decide +kernel

private theorem ok_root_9_8_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.l T4_8.r T5_4.r suffix2106 = some suffix2119 := by decide +kernel

private theorem ok_root_9_8_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.r T4_8.l T5_4.l suffix2119 = some suffix2120 := by decide +kernel

private theorem ok_root_9_8_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.r T4_8.l T5_4.r suffix2120 = some suffix2227 := by decide +kernel

private theorem ok_root_9_8_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.r T4_8.r T5_4.l suffix2227 = some suffix2227 := by decide +kernel

private theorem ok_root_9_8_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.r T4_8.r T5_4.r suffix2227 = some suffix2237 := by decide +kernel

private theorem ok_root_9_8_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.l T4_8.l T5_4.l suffix2237 = some suffix2238 := by decide +kernel

private theorem ok_root_9_8_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.l T4_8.l T5_4.r suffix2238 = some suffix2251 := by decide +kernel

private theorem ok_root_9_8_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.l T4_8.r T5_4.l suffix2251 = some suffix2251 := by decide +kernel

private theorem ok_root_9_8_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.l T4_8.r T5_4.r suffix2251 = some suffix2253 := by decide +kernel

private theorem ok_root_9_8_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.r T4_8.l T5_4.l suffix2253 = some suffix2254 := by decide +kernel

private theorem ok_root_9_8_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.r T4_8.l T5_4.r suffix2254 = some suffix2264 := by decide +kernel

private theorem ok_root_9_8_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.r T4_8.r T5_4.l suffix2264 = some suffix2264 := by decide +kernel

private theorem ok_root_9_8_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.r T4_8.r T5_4.r suffix2264 = some suffix2267 := by decide +kernel

private theorem ok_root_9_8_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_9.v).add T4_8.v).add T5_4.v) T1_4 T2_8 T3_9 T4_8 T5_4 suffix1751 = some suffix2267 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_8 T3_9 T4_8 T5_4 suffix1752 = some suffix2267
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1753)
            · exact ok_root_9_8_4_b0
            · exact ok_root_9_8_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
            · exact ok_root_9_8_4_b2
            · exact ok_root_9_8_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
            · exact ok_root_9_8_4_b4
            · exact ok_root_9_8_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
            · exact ok_root_9_8_4_b6
            · exact ok_root_9_8_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_9_8_4_b8
            · exact ok_root_9_8_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_9_8_4_b10
            · exact ok_root_9_8_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_9_8_4_b12
            · exact ok_root_9_8_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_9_8_4_b14
            · exact ok_root_9_8_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2237)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
            · exact ok_root_9_8_4_b16
            · exact ok_root_9_8_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
            · exact ok_root_9_8_4_b18
            · exact ok_root_9_8_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_9_8_4_b20
            · exact ok_root_9_8_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_9_8_4_b22
            · exact ok_root_9_8_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
            · exact ok_root_9_8_4_b24
            · exact ok_root_9_8_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
            · exact ok_root_9_8_4_b26
            · exact ok_root_9_8_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
            · exact ok_root_9_8_4_b28
            · exact ok_root_9_8_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
            · exact ok_root_9_8_4_b30
            · exact ok_root_9_8_4_b31

private theorem ok_root_9_8_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_8.l T3_9.l T4_8.l T5_5.l suffix2268 = some suffix2269 := by decide +kernel

private theorem ok_root_9_8_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_8.l T3_9.l T4_8.l T5_5.r suffix2269 = some suffix2270 := by decide +kernel

private theorem ok_root_9_8_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_8.l T3_9.l T4_8.r T5_5.l suffix2270 = some suffix2271 := by decide +kernel

private theorem ok_root_9_8_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_8.l T3_9.l T4_8.r T5_5.r suffix2271 = some suffix2272 := by decide +kernel

private theorem ok_root_9_8_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_8.l T3_9.r T4_8.l T5_5.l suffix2272 = some suffix2273 := by decide +kernel

private theorem ok_root_9_8_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_8.l T3_9.r T4_8.l T5_5.r suffix2273 = some suffix2274 := by decide +kernel

private theorem ok_root_9_8_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_8.l T3_9.r T4_8.r T5_5.l suffix2274 = some suffix2275 := by decide +kernel

private theorem ok_root_9_8_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_8.l T3_9.r T4_8.r T5_5.r suffix2275 = some suffix2276 := by decide +kernel

private theorem ok_root_9_8_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_8.r T3_9.l T4_8.l T5_5.l suffix2276 = some suffix2277 := by decide +kernel

private theorem ok_root_9_8_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_8.r T3_9.l T4_8.l T5_5.r suffix2277 = some suffix2277 := by decide +kernel

private theorem ok_root_9_8_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_8.r T3_9.l T4_8.r T5_5.l suffix2277 = some suffix2277 := by decide +kernel

private theorem ok_root_9_8_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_8.r T3_9.l T4_8.r T5_5.r suffix2277 = some suffix2277 := by decide +kernel

private theorem ok_root_9_8_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_8.r T3_9.r T4_8.l T5_5.l suffix2277 = some suffix2277 := by decide +kernel

private theorem ok_root_9_8_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_8.r T3_9.r T4_8.l T5_5.r suffix2277 = some suffix2277 := by decide +kernel

private theorem ok_root_9_8_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_8.r T3_9.r T4_8.r T5_5.l suffix2277 = some suffix2278 := by decide +kernel

private theorem ok_root_9_8_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_8.r T3_9.r T4_8.r T5_5.r suffix2278 = some suffix2279 := by decide +kernel

private theorem ok_root_9_8_5_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.l suffix2280 = some suffix2313 := by decide +kernel

private theorem ok_root_9_8_5_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.r suffix2313 = some suffix2344 := by decide +kernel

private theorem ok_root_9_8_5_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.l suffix2344 = some suffix2377 := by decide +kernel

private theorem ok_root_9_8_5_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.r suffix2377 = some suffix2408 := by decide +kernel

private theorem ok_root_9_8_5_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.l suffix2408 = some suffix2441 := by decide +kernel

private theorem ok_root_9_8_5_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.r suffix2441 = some suffix2442 := by decide +kernel

private theorem ok_root_9_8_5_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.l suffix2442 = some suffix2475 := by decide +kernel

private theorem ok_root_9_8_5_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.r suffix2475 = some suffix2508 := by decide +kernel

private theorem ok_root_9_8_5_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.l suffix2508 = some suffix2509 := by decide +kernel

private theorem ok_root_9_8_5_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.r suffix2509 = some suffix2510 := by decide +kernel

private theorem ok_root_9_8_5_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.l suffix2510 = some suffix2511 := by decide +kernel

private theorem ok_root_9_8_5_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.r suffix2511 = some suffix2512 := by decide +kernel

private theorem ok_root_9_8_5_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.l suffix2512 = some suffix2513 := by decide +kernel

private theorem ok_root_9_8_5_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.r suffix2513 = some suffix2514 := by decide +kernel

private theorem ok_root_9_8_5_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.l suffix2514 = some suffix2515 := by decide +kernel

private theorem ok_root_9_8_5_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.r suffix2515 = some suffix2516 := by decide +kernel

private theorem ok_root_9_8_5_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.l suffix2516 = some suffix2549 := by decide +kernel

private theorem ok_root_9_8_5_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.r suffix2549 = some suffix2582 := by decide +kernel

private theorem ok_root_9_8_5_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.l suffix2582 = some suffix2615 := by decide +kernel

private theorem ok_root_9_8_5_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.r suffix2615 = some suffix2648 := by decide +kernel

private theorem ok_root_9_8_5_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.l suffix2648 = some suffix2681 := by decide +kernel

private theorem ok_root_9_8_5_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.r suffix2681 = some suffix2714 := by decide +kernel

private theorem ok_root_9_8_5_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.l suffix2714 = some suffix2747 := by decide +kernel

private theorem ok_root_9_8_5_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.r suffix2747 = some suffix2780 := by decide +kernel

private theorem ok_root_9_8_5_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.l suffix2780 = some suffix2813 := by decide +kernel

private theorem ok_root_9_8_5_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.r suffix2813 = some suffix2814 := by decide +kernel

private theorem ok_root_9_8_5_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.l suffix2814 = some suffix2847 := by decide +kernel

private theorem ok_root_9_8_5_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.r suffix2847 = some suffix2880 := by decide +kernel

private theorem ok_root_9_8_5_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.l suffix2880 = some suffix2913 := by decide +kernel

private theorem ok_root_9_8_5_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.r suffix2913 = some suffix2945 := by decide +kernel

private theorem ok_root_9_8_5_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.l suffix2945 = some suffix2978 := by decide +kernel

private theorem ok_root_9_8_5_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.r suffix2978 = some suffix3011 := by decide +kernel

private theorem ok_root_9_8_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_8.l T3_9.l T4_8.l T5_5.l suffix2279 = some suffix3011 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_8.l T3_9.l T4_8.l T5_5.l suffix2280 = some suffix3011
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2408)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
            · exact ok_root_9_8_5_b16_b0
            · exact ok_root_9_8_5_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2377)
            · exact ok_root_9_8_5_b16_b2
            · exact ok_root_9_8_5_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2441)
            · exact ok_root_9_8_5_b16_b4
            · exact ok_root_9_8_5_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2475)
            · exact ok_root_9_8_5_b16_b6
            · exact ok_root_9_8_5_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2512)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
            · exact ok_root_9_8_5_b16_b8
            · exact ok_root_9_8_5_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
            · exact ok_root_9_8_5_b16_b10
            · exact ok_root_9_8_5_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2513)
            · exact ok_root_9_8_5_b16_b12
            · exact ok_root_9_8_5_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
            · exact ok_root_9_8_5_b16_b14
            · exact ok_root_9_8_5_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2780)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2648)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2549)
            · exact ok_root_9_8_5_b16_b16
            · exact ok_root_9_8_5_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2615)
            · exact ok_root_9_8_5_b16_b18
            · exact ok_root_9_8_5_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
            · exact ok_root_9_8_5_b16_b20
            · exact ok_root_9_8_5_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2747)
            · exact ok_root_9_8_5_b16_b22
            · exact ok_root_9_8_5_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2813)
            · exact ok_root_9_8_5_b16_b24
            · exact ok_root_9_8_5_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
            · exact ok_root_9_8_5_b16_b26
            · exact ok_root_9_8_5_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2913)
            · exact ok_root_9_8_5_b16_b28
            · exact ok_root_9_8_5_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2978)
            · exact ok_root_9_8_5_b16_b30
            · exact ok_root_9_8_5_b16_b31

private theorem ok_root_9_8_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_8.l T3_9.l T4_8.l T5_5.r suffix3011 = some suffix3099 := by decide +kernel

private theorem ok_root_9_8_5_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.l suffix3100 = some suffix3117 := by decide +kernel

private theorem ok_root_9_8_5_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.r suffix3117 = some suffix3136 := by decide +kernel

private theorem ok_root_9_8_5_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.l suffix3136 = some suffix3137 := by decide +kernel

private theorem ok_root_9_8_5_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.r suffix3137 = some suffix3138 := by decide +kernel

private theorem ok_root_9_8_5_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.r.l T5_5.l.l suffix3138 = some suffix3161 := by decide +kernel

private theorem ok_root_9_8_5_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.r.l T5_5.l.r suffix3161 = some suffix3189 := by decide +kernel

private theorem ok_root_9_8_5_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.r.r T5_5.l.l suffix3189 = some suffix3190 := by decide +kernel

private theorem ok_root_9_8_5_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.r.r T5_5.l.r suffix3190 = some suffix3191 := by decide +kernel

private theorem ok_root_9_8_5_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.r.l T5_5.l.l suffix3191 = some suffix3192 := by decide +kernel

private theorem ok_root_9_8_5_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.r.l T5_5.l.r suffix3192 = some suffix3193 := by decide +kernel

private theorem ok_root_9_8_5_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.r.r T5_5.l.l suffix3193 = some suffix3193 := by decide +kernel

private theorem ok_root_9_8_5_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.r.r T5_5.l.r suffix3193 = some suffix3193 := by decide +kernel

private theorem ok_root_9_8_5_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.r.l T5_5.l.l suffix3193 = some suffix3194 := by decide +kernel

private theorem ok_root_9_8_5_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.r.l T5_5.l.r suffix3194 = some suffix3195 := by decide +kernel

private theorem ok_root_9_8_5_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.r.r T5_5.l.l suffix3195 = some suffix3196 := by decide +kernel

private theorem ok_root_9_8_5_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.r.r T5_5.l.r suffix3196 = some suffix3197 := by decide +kernel

private theorem ok_root_9_8_5_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.l suffix3197 = some suffix3229 := by decide +kernel

private theorem ok_root_9_8_5_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.r suffix3229 = some suffix3262 := by decide +kernel

private theorem ok_root_9_8_5_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.l suffix3262 = some suffix3263 := by decide +kernel

private theorem ok_root_9_8_5_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.r suffix3263 = some suffix3270 := by decide +kernel

private theorem ok_root_9_8_5_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.r.l T5_5.l.l suffix3270 = some suffix3303 := by decide +kernel

private theorem ok_root_9_8_5_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.r.l T5_5.l.r suffix3303 = some suffix3336 := by decide +kernel

private theorem ok_root_9_8_5_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.r.r T5_5.l.l suffix3336 = some suffix3349 := by decide +kernel

private theorem ok_root_9_8_5_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.r.r T5_5.l.r suffix3349 = some suffix3369 := by decide +kernel

private theorem ok_root_9_8_5_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.r.l T5_5.l.l suffix3369 = some suffix3389 := by decide +kernel

private theorem ok_root_9_8_5_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.r.l T5_5.l.r suffix3389 = some suffix3390 := by decide +kernel

private theorem ok_root_9_8_5_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.r.r T5_5.l.l suffix3390 = some suffix3391 := by decide +kernel

private theorem ok_root_9_8_5_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.r.r T5_5.l.r suffix3391 = some suffix3392 := by decide +kernel

private theorem ok_root_9_8_5_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.r.l T5_5.l.l suffix3392 = some suffix3424 := by decide +kernel

private theorem ok_root_9_8_5_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.r.l T5_5.l.r suffix3424 = some suffix3457 := by decide +kernel

private theorem ok_root_9_8_5_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.r.r T5_5.l.l suffix3457 = some suffix3458 := by decide +kernel

private theorem ok_root_9_8_5_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.r.r T5_5.l.r suffix3458 = some suffix3475 := by decide +kernel

private theorem ok_root_9_8_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_8.l T3_9.l T4_8.r T5_5.l suffix3099 = some suffix3475 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_8.l T3_9.l T4_8.r T5_5.l suffix3100 = some suffix3475
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3197)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3191)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
            · exact ok_root_9_8_5_b18_b0
            · exact ok_root_9_8_5_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3137)
            · exact ok_root_9_8_5_b18_b2
            · exact ok_root_9_8_5_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
            · exact ok_root_9_8_5_b18_b4
            · exact ok_root_9_8_5_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3190)
            · exact ok_root_9_8_5_b18_b6
            · exact ok_root_9_8_5_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3192)
            · exact ok_root_9_8_5_b18_b8
            · exact ok_root_9_8_5_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
            · exact ok_root_9_8_5_b18_b10
            · exact ok_root_9_8_5_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
            · exact ok_root_9_8_5_b18_b12
            · exact ok_root_9_8_5_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3196)
            · exact ok_root_9_8_5_b18_b14
            · exact ok_root_9_8_5_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3369)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3229)
            · exact ok_root_9_8_5_b18_b16
            · exact ok_root_9_8_5_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3263)
            · exact ok_root_9_8_5_b18_b18
            · exact ok_root_9_8_5_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3303)
            · exact ok_root_9_8_5_b18_b20
            · exact ok_root_9_8_5_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3349)
            · exact ok_root_9_8_5_b18_b22
            · exact ok_root_9_8_5_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3389)
            · exact ok_root_9_8_5_b18_b24
            · exact ok_root_9_8_5_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3391)
            · exact ok_root_9_8_5_b18_b26
            · exact ok_root_9_8_5_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3424)
            · exact ok_root_9_8_5_b18_b28
            · exact ok_root_9_8_5_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3458)
            · exact ok_root_9_8_5_b18_b30
            · exact ok_root_9_8_5_b18_b31

private theorem ok_root_9_8_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_8.l T3_9.l T4_8.r T5_5.r suffix3475 = some suffix3593 := by decide +kernel

private theorem ok_root_9_8_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.r.l T4_8.l.l T5_5.l.l suffix3594 = some suffix3595 := by decide +kernel

private theorem ok_root_9_8_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.r.l T4_8.l.l T5_5.l.r suffix3595 = some suffix3596 := by decide +kernel

private theorem ok_root_9_8_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.r.l T4_8.l.r T5_5.l.l suffix3596 = some suffix3597 := by decide +kernel

private theorem ok_root_9_8_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.r.l T4_8.l.r T5_5.l.r suffix3597 = some suffix3598 := by decide +kernel

private theorem ok_root_9_8_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.r.r T4_8.l.l T5_5.l.l suffix3598 = some suffix3599 := by decide +kernel

private theorem ok_root_9_8_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.r.r T4_8.l.l T5_5.l.r suffix3599 = some suffix3599 := by decide +kernel

private theorem ok_root_9_8_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.r.r T4_8.l.r T5_5.l.l suffix3599 = some suffix3600 := by decide +kernel

private theorem ok_root_9_8_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.r.r T4_8.l.r T5_5.l.r suffix3600 = some suffix3601 := by decide +kernel

private theorem ok_root_9_8_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.r.l T4_8.l.l T5_5.l.l suffix3601 = some suffix3602 := by decide +kernel

private theorem ok_root_9_8_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.r.l T4_8.l.l T5_5.l.r suffix3602 = some suffix3603 := by decide +kernel

private theorem ok_root_9_8_5_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.r.l T4_8.l.r T5_5.l.l suffix3603 = some suffix3604 := by decide +kernel

private theorem ok_root_9_8_5_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.r.l T4_8.l.r T5_5.l.r suffix3604 = some suffix3605 := by decide +kernel

private theorem ok_root_9_8_5_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.r.r T4_8.l.l T5_5.l.l suffix3605 = some suffix3605 := by decide +kernel

private theorem ok_root_9_8_5_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.r.r T4_8.l.l T5_5.l.r suffix3605 = some suffix3605 := by decide +kernel

private theorem ok_root_9_8_5_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.r.r T4_8.l.r T5_5.l.l suffix3605 = some suffix3606 := by decide +kernel

private theorem ok_root_9_8_5_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.r.r T4_8.l.r T5_5.l.r suffix3606 = some suffix3607 := by decide +kernel

private theorem ok_root_9_8_5_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.r.l T4_8.l.l T5_5.l.l suffix3607 = some suffix3640 := by decide +kernel

private theorem ok_root_9_8_5_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.r.l T4_8.l.l T5_5.l.r suffix3640 = some suffix3658 := by decide +kernel

private theorem ok_root_9_8_5_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.r.l T4_8.l.r T5_5.l.l suffix3658 = some suffix3691 := by decide +kernel

private theorem ok_root_9_8_5_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.r.l T4_8.l.r T5_5.l.r suffix3691 = some suffix3723 := by decide +kernel

private theorem ok_root_9_8_5_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.r.r T4_8.l.l T5_5.l.l suffix3723 = some suffix3724 := by decide +kernel

private theorem ok_root_9_8_5_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.r.r T4_8.l.l T5_5.l.r suffix3724 = some suffix3725 := by decide +kernel

private theorem ok_root_9_8_5_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.r.r T4_8.l.r T5_5.l.l suffix3725 = some suffix3726 := by decide +kernel

private theorem ok_root_9_8_5_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.r.r T4_8.l.r T5_5.l.r suffix3726 = some suffix3727 := by decide +kernel

private theorem ok_root_9_8_5_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.r.l T4_8.l.l T5_5.l.l suffix3727 = some suffix3758 := by decide +kernel

private theorem ok_root_9_8_5_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.r.l T4_8.l.l T5_5.l.r suffix3758 = some suffix3781 := by decide +kernel

private theorem ok_root_9_8_5_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.r.l T4_8.l.r T5_5.l.l suffix3781 = some suffix3814 := by decide +kernel

private theorem ok_root_9_8_5_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.r.l T4_8.l.r T5_5.l.r suffix3814 = some suffix3847 := by decide +kernel

private theorem ok_root_9_8_5_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.r.r T4_8.l.l T5_5.l.l suffix3847 = some suffix3848 := by decide +kernel

private theorem ok_root_9_8_5_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.r.r T4_8.l.l T5_5.l.r suffix3848 = some suffix3849 := by decide +kernel

private theorem ok_root_9_8_5_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.r.r T4_8.l.r T5_5.l.l suffix3849 = some suffix3850 := by decide +kernel

private theorem ok_root_9_8_5_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.r.r T4_8.l.r T5_5.l.r suffix3850 = some suffix3851 := by decide +kernel

private theorem ok_root_9_8_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_8.l T3_9.r T4_8.l T5_5.l suffix3593 = some suffix3851 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_8.l T3_9.r T4_8.l T5_5.l suffix3594 = some suffix3851
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3607)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3601)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3598)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3595)
            · exact ok_root_9_8_5_b20_b0
            · exact ok_root_9_8_5_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3597)
            · exact ok_root_9_8_5_b20_b2
            · exact ok_root_9_8_5_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3599)
            · exact ok_root_9_8_5_b20_b4
            · exact ok_root_9_8_5_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3600)
            · exact ok_root_9_8_5_b20_b6
            · exact ok_root_9_8_5_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
            · exact ok_root_9_8_5_b20_b8
            · exact ok_root_9_8_5_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3604)
            · exact ok_root_9_8_5_b20_b10
            · exact ok_root_9_8_5_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
            · exact ok_root_9_8_5_b20_b12
            · exact ok_root_9_8_5_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3606)
            · exact ok_root_9_8_5_b20_b14
            · exact ok_root_9_8_5_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3727)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3723)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3640)
            · exact ok_root_9_8_5_b20_b16
            · exact ok_root_9_8_5_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3691)
            · exact ok_root_9_8_5_b20_b18
            · exact ok_root_9_8_5_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3724)
            · exact ok_root_9_8_5_b20_b20
            · exact ok_root_9_8_5_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3726)
            · exact ok_root_9_8_5_b20_b22
            · exact ok_root_9_8_5_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3847)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3781)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3758)
            · exact ok_root_9_8_5_b20_b24
            · exact ok_root_9_8_5_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
            · exact ok_root_9_8_5_b20_b26
            · exact ok_root_9_8_5_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3848)
            · exact ok_root_9_8_5_b20_b28
            · exact ok_root_9_8_5_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3850)
            · exact ok_root_9_8_5_b20_b30
            · exact ok_root_9_8_5_b20_b31

private theorem ok_root_9_8_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_8.l T3_9.r T4_8.l T5_5.r suffix3851 = some suffix3873 := by decide +kernel

private theorem ok_root_9_8_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_8.l T3_9.r T4_8.r T5_5.l suffix3873 = some suffix4095 := by decide +kernel

private theorem ok_root_9_8_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_8.l T3_9.r T4_8.r T5_5.r suffix4095 = some suffix4190 := by decide +kernel

private theorem ok_root_9_8_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_8.r T3_9.l T4_8.l T5_5.l suffix4190 = some suffix4234 := by decide +kernel

private theorem ok_root_9_8_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_8.r T3_9.l T4_8.l T5_5.r suffix4234 = some suffix4235 := by decide +kernel

private theorem ok_root_9_8_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_8.r T3_9.l T4_8.r T5_5.l suffix4235 = some suffix4246 := by decide +kernel

private theorem ok_root_9_8_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_8.r T3_9.l T4_8.r T5_5.r suffix4246 = some suffix4247 := by decide +kernel

private theorem ok_root_9_8_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_8.r T3_9.r T4_8.l T5_5.l suffix4247 = some suffix4264 := by decide +kernel

private theorem ok_root_9_8_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_8.r T3_9.r T4_8.l T5_5.r suffix4264 = some suffix4268 := by decide +kernel

private theorem ok_root_9_8_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_8.r T3_9.r T4_8.r T5_5.l suffix4268 = some suffix4287 := by decide +kernel

private theorem ok_root_9_8_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_8.r T3_9.r T4_8.r T5_5.r suffix4287 = some suffix4300 := by decide +kernel

private theorem ok_root_9_8_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_9.v).add T4_8.v).add T5_5.v) T1_4 T2_8 T3_9 T4_8 T5_5 suffix2267 = some suffix4300 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_8 T3_9 T4_8 T5_5 suffix2268 = some suffix4300
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2279)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2276)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2269)
            · exact ok_root_9_8_5_b0
            · exact ok_root_9_8_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
            · exact ok_root_9_8_5_b2
            · exact ok_root_9_8_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
            · exact ok_root_9_8_5_b4
            · exact ok_root_9_8_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2275)
            · exact ok_root_9_8_5_b6
            · exact ok_root_9_8_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
            · exact ok_root_9_8_5_b8
            · exact ok_root_9_8_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
            · exact ok_root_9_8_5_b10
            · exact ok_root_9_8_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
            · exact ok_root_9_8_5_b12
            · exact ok_root_9_8_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2278)
            · exact ok_root_9_8_5_b14
            · exact ok_root_9_8_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4190)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
            · exact ok_root_9_8_5_b16
            · exact ok_root_9_8_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3475)
            · exact ok_root_9_8_5_b18
            · exact ok_root_9_8_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3851)
            · exact ok_root_9_8_5_b20
            · exact ok_root_9_8_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4095)
            · exact ok_root_9_8_5_b22
            · exact ok_root_9_8_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4234)
            · exact ok_root_9_8_5_b24
            · exact ok_root_9_8_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4246)
            · exact ok_root_9_8_5_b26
            · exact ok_root_9_8_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
            · exact ok_root_9_8_5_b28
            · exact ok_root_9_8_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4287)
            · exact ok_root_9_8_5_b30
            · exact ok_root_9_8_5_b31

private theorem ok_root_9_8_6 : run_root_9_8 T5_6 suffix4300 = some suffix4307 := by decide +kernel

private theorem ok_root_9_8_7 : run_root_9_8 T5_7 suffix4307 = some suffix4307 := by decide +kernel

private theorem ok_root_9_8_8 : run_root_9_8 T5_8 suffix4307 = some suffix4307 := by decide +kernel

private theorem ok_root_9_8_9 : run_root_9_8 T5_9 suffix4307 = some suffix4307 := by decide +kernel

private theorem ok_root_9_8_10 : run_root_9_8 T5_10 suffix4307 = some suffix4307 := by decide +kernel

private theorem ok_root_9_8_11 : run_root_9_8 T5_11 suffix4307 = some suffix4307 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix1750 = some suffix4307 := by
  have h12 : allH [] run_root_9_8 suffix4307 = some suffix4307 := rfl
  have h11 := prepend (f := run_root_9_8) ok_root_9_8_11 h12
  have h10 := prepend (f := run_root_9_8) ok_root_9_8_10 h11
  have h9 := prepend (f := run_root_9_8) ok_root_9_8_9 h10
  have h8 := prepend (f := run_root_9_8) ok_root_9_8_8 h9
  have h7 := prepend (f := run_root_9_8) ok_root_9_8_7 h8
  have h6 := prepend (f := run_root_9_8) ok_root_9_8_6 h7
  have h5 := prepend (f := run_root_9_8) ok_root_9_8_5 h6
  have h4 := prepend (f := run_root_9_8) ok_root_9_8_4 h5
  have h3 := prepend (f := run_root_9_8) ok_root_9_8_3 h4
  have h2 := prepend (f := run_root_9_8) ok_root_9_8_2 h3
  have h1 := prepend (f := run_root_9_8) ok_root_9_8_1 h2
  have h0 := prepend (f := run_root_9_8) ok_root_9_8_0 h1
  exact h0

private theorem ok_root_9_9 : run_root_9 T4_9 suffix4307 = some suffix4340 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix4340 = some suffix4340 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix4340 = some suffix4340 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix1134 = some suffix4340 := by
  have h12 : allH [] run_root_9 suffix4340 = some suffix4340 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix4340 = some suffix4385 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4385 = some suffix4390 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_8.v) T1_4 T2_8 L3 L4 L5 suffix0 = some suffix4390 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_08

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_4_8 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_8 L3 L4 L5 hs_4_8 = true := by
  rw [Replay04_08.original]
  exact Replay04_08.checked
#print axioms sub2_4_8
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_4_8 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
