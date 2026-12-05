import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell07_05
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_5.v).add v.v) T1_7 T2_5 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix2 = some suffix3 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix3 = some suffix13 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix13 = some suffix132 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix132 = some suffix207 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix207 = some suffix225 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix225 = some suffix248 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix248 = some suffix290 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_5.v).add T3_8.v).add v.v) T1_7 T2_5 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix290 = some suffix290 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix290 = some suffix291 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix291 = some suffix293 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix293 = some suffix295 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix295 = some suffix303 := by decide +kernel

private noncomputable def run_root_8_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_8.v).add T4_5.v).add v.v) T1_7 T2_5 T3_8 T4_5 v

private theorem ok_root_8_5_0 : run_root_8_5 T5_0 suffix303 = some suffix303 := by decide +kernel

private theorem ok_root_8_5_1 : run_root_8_5 T5_1 suffix303 = some suffix303 := by decide +kernel

private theorem ok_root_8_5_2 : run_root_8_5 T5_2 suffix303 = some suffix303 := by decide +kernel

private theorem ok_root_8_5_3 : run_root_8_5 T5_3 suffix303 = some suffix303 := by decide +kernel

private theorem ok_root_8_5_4 : run_root_8_5 T5_4 suffix303 = some suffix303 := by decide +kernel

private theorem ok_root_8_5_5 : run_root_8_5 T5_5 suffix303 = some suffix303 := by decide +kernel

private theorem ok_root_8_5_6 : run_root_8_5 T5_6 suffix303 = some suffix304 := by decide +kernel

private theorem ok_root_8_5_7 : run_root_8_5 T5_7 suffix304 = some suffix305 := by decide +kernel

private theorem ok_root_8_5_8 : run_root_8_5 T5_8 suffix305 = some suffix306 := by decide +kernel

private theorem ok_root_8_5_9 : run_root_8_5 T5_9 suffix306 = some suffix371 := by decide +kernel

private theorem ok_root_8_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.l T3_8.l T4_5.l T5_10.l suffix372 = some suffix376 := by decide +kernel

private theorem ok_root_8_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.l T3_8.l T4_5.l T5_10.r suffix376 = some suffix376 := by decide +kernel

private theorem ok_root_8_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.l T3_8.l T4_5.r T5_10.l suffix376 = some suffix377 := by decide +kernel

private theorem ok_root_8_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.l T3_8.l T4_5.r T5_10.r suffix377 = some suffix378 := by decide +kernel

private theorem ok_root_8_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.l T3_8.r T4_5.l T5_10.l suffix378 = some suffix381 := by decide +kernel

private theorem ok_root_8_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.l T3_8.r T4_5.l T5_10.r suffix381 = some suffix381 := by decide +kernel

private theorem ok_root_8_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.l T3_8.r T4_5.r T5_10.l suffix381 = some suffix382 := by decide +kernel

private theorem ok_root_8_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.l T3_8.r T4_5.r T5_10.r suffix382 = some suffix383 := by decide +kernel

private theorem ok_root_8_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.r T3_8.l T4_5.l T5_10.l suffix383 = some suffix541 := by decide +kernel

private theorem ok_root_8_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.r T3_8.l T4_5.l T5_10.r suffix541 = some suffix578 := by decide +kernel

private theorem ok_root_8_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.r T3_8.l T4_5.r T5_10.l suffix578 = some suffix750 := by decide +kernel

private theorem ok_root_8_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.r T3_8.l T4_5.r T5_10.r suffix750 = some suffix827 := by decide +kernel

private theorem ok_root_8_5_10_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.l suffix828 = some suffix829 := by decide +kernel

private theorem ok_root_8_5_10_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.r suffix829 = some suffix830 := by decide +kernel

private theorem ok_root_8_5_10_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.l suffix830 = some suffix847 := by decide +kernel

private theorem ok_root_8_5_10_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.r suffix847 = some suffix872 := by decide +kernel

private theorem ok_root_8_5_10_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.l suffix872 = some suffix873 := by decide +kernel

private theorem ok_root_8_5_10_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.r suffix873 = some suffix874 := by decide +kernel

private theorem ok_root_8_5_10_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.l suffix874 = some suffix880 := by decide +kernel

private theorem ok_root_8_5_10_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.r suffix880 = some suffix894 := by decide +kernel

private theorem ok_root_8_5_10_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.l suffix894 = some suffix895 := by decide +kernel

private theorem ok_root_8_5_10_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.r suffix895 = some suffix920 := by decide +kernel

private theorem ok_root_8_5_10_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.l suffix920 = some suffix953 := by decide +kernel

private theorem ok_root_8_5_10_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.r suffix953 = some suffix986 := by decide +kernel

private theorem ok_root_8_5_10_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.l suffix986 = some suffix987 := by decide +kernel

private theorem ok_root_8_5_10_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.r suffix987 = some suffix1003 := by decide +kernel

private theorem ok_root_8_5_10_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.l suffix1003 = some suffix1030 := by decide +kernel

private theorem ok_root_8_5_10_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.r suffix1030 = some suffix1063 := by decide +kernel

private theorem ok_root_8_5_10_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.l suffix1063 = some suffix1063 := by decide +kernel

private theorem ok_root_8_5_10_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.r suffix1063 = some suffix1063 := by decide +kernel

private theorem ok_root_8_5_10_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.l suffix1063 = some suffix1064 := by decide +kernel

private theorem ok_root_8_5_10_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.r suffix1064 = some suffix1065 := by decide +kernel

private theorem ok_root_8_5_10_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.l suffix1065 = some suffix1065 := by decide +kernel

private theorem ok_root_8_5_10_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.r suffix1065 = some suffix1065 := by decide +kernel

private theorem ok_root_8_5_10_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.l suffix1065 = some suffix1066 := by decide +kernel

private theorem ok_root_8_5_10_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.r suffix1066 = some suffix1067 := by decide +kernel

private theorem ok_root_8_5_10_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.l suffix1067 = some suffix1068 := by decide +kernel

private theorem ok_root_8_5_10_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.r suffix1068 = some suffix1069 := by decide +kernel

private theorem ok_root_8_5_10_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.l suffix1069 = some suffix1070 := by decide +kernel

private theorem ok_root_8_5_10_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.r suffix1070 = some suffix1097 := by decide +kernel

private theorem ok_root_8_5_10_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.l suffix1097 = some suffix1098 := by decide +kernel

private theorem ok_root_8_5_10_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.r suffix1098 = some suffix1099 := by decide +kernel

private theorem ok_root_8_5_10_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.l suffix1099 = some suffix1100 := by decide +kernel

private theorem ok_root_8_5_10_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.r suffix1100 = some suffix1120 := by decide +kernel

private theorem ok_root_8_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.r T3_8.r T4_5.l T5_10.l suffix827 = some suffix1120 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_8.r T4_5.l T5_10.l suffix828 = some suffix1120
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix829)
            · exact ok_root_8_5_10_b12_b0
            · exact ok_root_8_5_10_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix847)
            · exact ok_root_8_5_10_b12_b2
            · exact ok_root_8_5_10_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
            · exact ok_root_8_5_10_b12_b4
            · exact ok_root_8_5_10_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix880)
            · exact ok_root_8_5_10_b12_b6
            · exact ok_root_8_5_10_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
            · exact ok_root_8_5_10_b12_b8
            · exact ok_root_8_5_10_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix953)
            · exact ok_root_8_5_10_b12_b10
            · exact ok_root_8_5_10_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
            · exact ok_root_8_5_10_b12_b12
            · exact ok_root_8_5_10_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
            · exact ok_root_8_5_10_b12_b14
            · exact ok_root_8_5_10_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1067)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
            · exact ok_root_8_5_10_b12_b16
            · exact ok_root_8_5_10_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
            · exact ok_root_8_5_10_b12_b18
            · exact ok_root_8_5_10_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_8_5_10_b12_b20
            · exact ok_root_8_5_10_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
            · exact ok_root_8_5_10_b12_b22
            · exact ok_root_8_5_10_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1068)
            · exact ok_root_8_5_10_b12_b24
            · exact ok_root_8_5_10_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
            · exact ok_root_8_5_10_b12_b26
            · exact ok_root_8_5_10_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1098)
            · exact ok_root_8_5_10_b12_b28
            · exact ok_root_8_5_10_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
            · exact ok_root_8_5_10_b12_b30
            · exact ok_root_8_5_10_b12_b31

private theorem ok_root_8_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.r T3_8.r T4_5.l T5_10.r suffix1120 = some suffix1246 := by decide +kernel

private theorem ok_root_8_5_10_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.l T5_10.l.l suffix1247 = some suffix1248 := by decide +kernel

private theorem ok_root_8_5_10_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.l T5_10.l.r suffix1248 = some suffix1249 := by decide +kernel

private theorem ok_root_8_5_10_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.r T5_10.l.l suffix1249 = some suffix1250 := by decide +kernel

private theorem ok_root_8_5_10_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.r T5_10.l.r suffix1250 = some suffix1251 := by decide +kernel

private theorem ok_root_8_5_10_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.l T5_10.l.l suffix1251 = some suffix1252 := by decide +kernel

private theorem ok_root_8_5_10_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.l T5_10.l.r suffix1252 = some suffix1253 := by decide +kernel

private theorem ok_root_8_5_10_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.r T5_10.l.l suffix1253 = some suffix1254 := by decide +kernel

private theorem ok_root_8_5_10_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.r T5_10.l.r suffix1254 = some suffix1255 := by decide +kernel

private theorem ok_root_8_5_10_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.r.l T5_10.l.l suffix1255 = some suffix1288 := by decide +kernel

private theorem ok_root_8_5_10_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.r.l T5_10.l.r suffix1288 = some suffix1321 := by decide +kernel

private theorem ok_root_8_5_10_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.r.r T5_10.l.l suffix1321 = some suffix1322 := by decide +kernel

private theorem ok_root_8_5_10_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.r.r T5_10.l.r suffix1322 = some suffix1355 := by decide +kernel

private theorem ok_root_8_5_10_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.r.l T5_10.l.l suffix1355 = some suffix1386 := by decide +kernel

private theorem ok_root_8_5_10_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.r.l T5_10.l.r suffix1386 = some suffix1419 := by decide +kernel

private theorem ok_root_8_5_10_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.r.r T5_10.l.l suffix1419 = some suffix1420 := by decide +kernel

private theorem ok_root_8_5_10_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.r.r T5_10.l.r suffix1420 = some suffix1451 := by decide +kernel

private theorem ok_root_8_5_10_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.r.l T5_10.l.l suffix1451 = some suffix1452 := by decide +kernel

private theorem ok_root_8_5_10_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.r.l T5_10.l.r suffix1452 = some suffix1453 := by decide +kernel

private theorem ok_root_8_5_10_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.r.r T5_10.l.l suffix1453 = some suffix1454 := by decide +kernel

private theorem ok_root_8_5_10_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.r.r T5_10.l.r suffix1454 = some suffix1455 := by decide +kernel

private theorem ok_root_8_5_10_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.r.l T5_10.l.l suffix1455 = some suffix1456 := by decide +kernel

private theorem ok_root_8_5_10_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.r.l T5_10.l.r suffix1456 = some suffix1457 := by decide +kernel

private theorem ok_root_8_5_10_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.r.r T5_10.l.l suffix1457 = some suffix1458 := by decide +kernel

private theorem ok_root_8_5_10_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.r.r T5_10.l.r suffix1458 = some suffix1459 := by decide +kernel

private theorem ok_root_8_5_10_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.r.l T5_10.l.l suffix1459 = some suffix1492 := by decide +kernel

private theorem ok_root_8_5_10_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.r.l T5_10.l.r suffix1492 = some suffix1525 := by decide +kernel

private theorem ok_root_8_5_10_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.r.r T5_10.l.l suffix1525 = some suffix1526 := by decide +kernel

private theorem ok_root_8_5_10_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.r.r T5_10.l.r suffix1526 = some suffix1559 := by decide +kernel

private theorem ok_root_8_5_10_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.r.l T5_10.l.l suffix1559 = some suffix1588 := by decide +kernel

private theorem ok_root_8_5_10_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.r.l T5_10.l.r suffix1588 = some suffix1621 := by decide +kernel

private theorem ok_root_8_5_10_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.l.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.r.r T5_10.l.l suffix1621 = some suffix1622 := by decide +kernel

private theorem ok_root_8_5_10_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.l.r.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.r.r T5_10.l.r suffix1622 = some suffix1655 := by decide +kernel

private theorem ok_root_8_5_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.r T3_8.r T4_5.r T5_10.l suffix1246 = some suffix1655 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_8.r T4_5.r T5_10.l suffix1247 = some suffix1655
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1255)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
            · exact ok_root_8_5_10_b14_b0
            · exact ok_root_8_5_10_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1250)
            · exact ok_root_8_5_10_b14_b2
            · exact ok_root_8_5_10_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1252)
            · exact ok_root_8_5_10_b14_b4
            · exact ok_root_8_5_10_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1254)
            · exact ok_root_8_5_10_b14_b6
            · exact ok_root_8_5_10_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
            · exact ok_root_8_5_10_b14_b8
            · exact ok_root_8_5_10_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
            · exact ok_root_8_5_10_b14_b10
            · exact ok_root_8_5_10_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1386)
            · exact ok_root_8_5_10_b14_b12
            · exact ok_root_8_5_10_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1420)
            · exact ok_root_8_5_10_b14_b14
            · exact ok_root_8_5_10_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1459)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1455)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
            · exact ok_root_8_5_10_b14_b16
            · exact ok_root_8_5_10_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1454)
            · exact ok_root_8_5_10_b14_b18
            · exact ok_root_8_5_10_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1456)
            · exact ok_root_8_5_10_b14_b20
            · exact ok_root_8_5_10_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1458)
            · exact ok_root_8_5_10_b14_b22
            · exact ok_root_8_5_10_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1492)
            · exact ok_root_8_5_10_b14_b24
            · exact ok_root_8_5_10_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1526)
            · exact ok_root_8_5_10_b14_b26
            · exact ok_root_8_5_10_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1588)
            · exact ok_root_8_5_10_b14_b28
            · exact ok_root_8_5_10_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
            · exact ok_root_8_5_10_b14_b30
            · exact ok_root_8_5_10_b14_b31

private theorem ok_root_8_5_10_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.l T5_10.r.l suffix1656 = some suffix1657 := by decide +kernel

private theorem ok_root_8_5_10_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.l T5_10.r.r suffix1657 = some suffix1658 := by decide +kernel

private theorem ok_root_8_5_10_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.r T5_10.r.l suffix1658 = some suffix1659 := by decide +kernel

private theorem ok_root_8_5_10_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_5.r.l T3_8.r.l T4_5.r.r T5_10.r.r suffix1659 = some suffix1659 := by decide +kernel

private theorem ok_root_8_5_10_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.l T5_10.r.l suffix1659 = some suffix1660 := by decide +kernel

private theorem ok_root_8_5_10_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.l T5_10.r.r suffix1660 = some suffix1661 := by decide +kernel

private theorem ok_root_8_5_10_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.r T5_10.r.l suffix1661 = some suffix1662 := by decide +kernel

private theorem ok_root_8_5_10_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_5.r.l T3_8.r.r T4_5.r.r T5_10.r.r suffix1662 = some suffix1662 := by decide +kernel

private theorem ok_root_8_5_10_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.r.l T5_10.r.l suffix1662 = some suffix1695 := by decide +kernel

private theorem ok_root_8_5_10_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.r.l T5_10.r.r suffix1695 = some suffix1696 := by decide +kernel

private theorem ok_root_8_5_10_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.r.r T5_10.r.l suffix1696 = some suffix1727 := by decide +kernel

private theorem ok_root_8_5_10_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_5.r.r T3_8.r.l T4_5.r.r T5_10.r.r suffix1727 = some suffix1728 := by decide +kernel

private theorem ok_root_8_5_10_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.r.l T5_10.r.l suffix1728 = some suffix1761 := by decide +kernel

private theorem ok_root_8_5_10_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.r.l T5_10.r.r suffix1761 = some suffix1762 := by decide +kernel

private theorem ok_root_8_5_10_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.r.r T5_10.r.l suffix1762 = some suffix1795 := by decide +kernel

private theorem ok_root_8_5_10_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.l T2_5.r.r T3_8.r.r T4_5.r.r T5_10.r.r suffix1795 = some suffix1796 := by decide +kernel

private theorem ok_root_8_5_10_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.r.l T5_10.r.l suffix1796 = some suffix1797 := by decide +kernel

private theorem ok_root_8_5_10_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.r.l T5_10.r.r suffix1797 = some suffix1797 := by decide +kernel

private theorem ok_root_8_5_10_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.r.r T5_10.r.l suffix1797 = some suffix1798 := by decide +kernel

private theorem ok_root_8_5_10_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_5.r.l T3_8.r.l T4_5.r.r T5_10.r.r suffix1798 = some suffix1798 := by decide +kernel

private theorem ok_root_8_5_10_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.r.l T5_10.r.l suffix1798 = some suffix1799 := by decide +kernel

private theorem ok_root_8_5_10_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.r.l T5_10.r.r suffix1799 = some suffix1799 := by decide +kernel

private theorem ok_root_8_5_10_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.r.r T5_10.r.l suffix1799 = some suffix1800 := by decide +kernel

private theorem ok_root_8_5_10_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_5.r.l T3_8.r.r T4_5.r.r T5_10.r.r suffix1800 = some suffix1800 := by decide +kernel

private theorem ok_root_8_5_10_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.r.l T5_10.r.l suffix1800 = some suffix1831 := by decide +kernel

private theorem ok_root_8_5_10_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.r.l T5_10.r.r suffix1831 = some suffix1832 := by decide +kernel

private theorem ok_root_8_5_10_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.r.r T5_10.r.l suffix1832 = some suffix1857 := by decide +kernel

private theorem ok_root_8_5_10_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_5.r.r T3_8.r.l T4_5.r.r T5_10.r.r suffix1857 = some suffix1858 := by decide +kernel

private theorem ok_root_8_5_10_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.r.l T5_10.r.l suffix1858 = some suffix1891 := by decide +kernel

private theorem ok_root_8_5_10_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.r.l T5_10.r.r suffix1891 = some suffix1892 := by decide +kernel

private theorem ok_root_8_5_10_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.r.r T5_10.r.l suffix1892 = some suffix1925 := by decide +kernel

private theorem ok_root_8_5_10_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_7.l.r T2_5.r.r T3_8.r.r T4_5.r.r T5_10.r.r suffix1925 = some suffix1926 := by decide +kernel

private theorem ok_root_8_5_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.r T3_8.r T4_5.r T5_10.r suffix1655 = some suffix1926 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_8.r T4_5.r T5_10.r suffix1656 = some suffix1926
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1796)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1657)
            · exact ok_root_8_5_10_b15_b0
            · exact ok_root_8_5_10_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
            · exact ok_root_8_5_10_b15_b2
            · exact ok_root_8_5_10_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1660)
            · exact ok_root_8_5_10_b15_b4
            · exact ok_root_8_5_10_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
            · exact ok_root_8_5_10_b15_b6
            · exact ok_root_8_5_10_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1695)
            · exact ok_root_8_5_10_b15_b8
            · exact ok_root_8_5_10_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
            · exact ok_root_8_5_10_b15_b10
            · exact ok_root_8_5_10_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
            · exact ok_root_8_5_10_b15_b12
            · exact ok_root_8_5_10_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
            · exact ok_root_8_5_10_b15_b14
            · exact ok_root_8_5_10_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
            · exact ok_root_8_5_10_b15_b16
            · exact ok_root_8_5_10_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
            · exact ok_root_8_5_10_b15_b18
            · exact ok_root_8_5_10_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
            · exact ok_root_8_5_10_b15_b20
            · exact ok_root_8_5_10_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
            · exact ok_root_8_5_10_b15_b22
            · exact ok_root_8_5_10_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1858)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1831)
            · exact ok_root_8_5_10_b15_b24
            · exact ok_root_8_5_10_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1857)
            · exact ok_root_8_5_10_b15_b26
            · exact ok_root_8_5_10_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1891)
            · exact ok_root_8_5_10_b15_b28
            · exact ok_root_8_5_10_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1925)
            · exact ok_root_8_5_10_b15_b30
            · exact ok_root_8_5_10_b15_b31

private theorem ok_root_8_5_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.l T3_8.l T4_5.l T5_10.l suffix1926 = some suffix1926 := by decide +kernel

private theorem ok_root_8_5_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.l T3_8.l T4_5.l T5_10.r suffix1926 = some suffix1926 := by decide +kernel

private theorem ok_root_8_5_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.l T3_8.l T4_5.r T5_10.l suffix1926 = some suffix1926 := by decide +kernel

private theorem ok_root_8_5_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.l T3_8.l T4_5.r T5_10.r suffix1926 = some suffix1926 := by decide +kernel

private theorem ok_root_8_5_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.l T3_8.r T4_5.l T5_10.l suffix1926 = some suffix1926 := by decide +kernel

private theorem ok_root_8_5_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.l T3_8.r T4_5.l T5_10.r suffix1926 = some suffix1926 := by decide +kernel

private theorem ok_root_8_5_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.l T3_8.r T4_5.r T5_10.l suffix1926 = some suffix1927 := by decide +kernel

private theorem ok_root_8_5_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.l T3_8.r T4_5.r T5_10.r suffix1927 = some suffix1927 := by decide +kernel

private theorem ok_root_8_5_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.r T3_8.l T4_5.l T5_10.l suffix1927 = some suffix1928 := by decide +kernel

private theorem ok_root_8_5_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.r T3_8.l T4_5.l T5_10.r suffix1928 = some suffix1928 := by decide +kernel

private theorem ok_root_8_5_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.r T3_8.l T4_5.r T5_10.l suffix1928 = some suffix1933 := by decide +kernel

private theorem ok_root_8_5_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.r T3_8.l T4_5.r T5_10.r suffix1933 = some suffix1935 := by decide +kernel

private theorem ok_root_8_5_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.r T3_8.r T4_5.l T5_10.l suffix1935 = some suffix1940 := by decide +kernel

private theorem ok_root_8_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.r T3_8.r T4_5.l T5_10.r suffix1940 = some suffix1941 := by decide +kernel

private theorem ok_root_8_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.r T3_8.r T4_5.r T5_10.l suffix1941 = some suffix1979 := by decide +kernel

private theorem ok_root_8_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.r T3_8.r T4_5.r T5_10.r suffix1979 = some suffix1991 := by decide +kernel

private theorem ok_root_8_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_8.v).add T4_5.v).add T5_10.v) T1_7 T2_5 T3_8 T4_5 T5_10 suffix371 = some suffix1991 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_5 T3_8 T4_5 T5_10 suffix372 = some suffix1991
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix383)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix378)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix376)
            · exact ok_root_8_5_10_b0
            · exact ok_root_8_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix377)
            · exact ok_root_8_5_10_b2
            · exact ok_root_8_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
            · exact ok_root_8_5_10_b4
            · exact ok_root_8_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix382)
            · exact ok_root_8_5_10_b6
            · exact ok_root_8_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
            · exact ok_root_8_5_10_b8
            · exact ok_root_8_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix750)
            · exact ok_root_8_5_10_b10
            · exact ok_root_8_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1120)
            · exact ok_root_8_5_10_b12
            · exact ok_root_8_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1655)
            · exact ok_root_8_5_10_b14
            · exact ok_root_8_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1927)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
            · exact ok_root_8_5_10_b16
            · exact ok_root_8_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
            · exact ok_root_8_5_10_b18
            · exact ok_root_8_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
            · exact ok_root_8_5_10_b20
            · exact ok_root_8_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1927)
            · exact ok_root_8_5_10_b22
            · exact ok_root_8_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1928)
            · exact ok_root_8_5_10_b24
            · exact ok_root_8_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
            · exact ok_root_8_5_10_b26
            · exact ok_root_8_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1940)
            · exact ok_root_8_5_10_b28
            · exact ok_root_8_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
            · exact ok_root_8_5_10_b30
            · exact ok_root_8_5_10_b31

private theorem ok_root_8_5_11 : run_root_8_5 T5_11 suffix1991 = some suffix1996 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix303 = some suffix1996 := by
  have h12 : allH [] run_root_8_5 suffix1996 = some suffix1996 := rfl
  have h11 := prepend (f := run_root_8_5) ok_root_8_5_11 h12
  have h10 := prepend (f := run_root_8_5) ok_root_8_5_10 h11
  have h9 := prepend (f := run_root_8_5) ok_root_8_5_9 h10
  have h8 := prepend (f := run_root_8_5) ok_root_8_5_8 h9
  have h7 := prepend (f := run_root_8_5) ok_root_8_5_7 h8
  have h6 := prepend (f := run_root_8_5) ok_root_8_5_6 h7
  have h5 := prepend (f := run_root_8_5) ok_root_8_5_5 h6
  have h4 := prepend (f := run_root_8_5) ok_root_8_5_4 h5
  have h3 := prepend (f := run_root_8_5) ok_root_8_5_3 h4
  have h2 := prepend (f := run_root_8_5) ok_root_8_5_2 h3
  have h1 := prepend (f := run_root_8_5) ok_root_8_5_1 h2
  have h0 := prepend (f := run_root_8_5) ok_root_8_5_0 h1
  exact h0

private theorem ok_root_8_6 : run_root_8 T4_6 suffix1996 = some suffix2037 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix2037 = some suffix2037 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix2037 = some suffix2037 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix2037 = some suffix2037 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix2037 = some suffix2038 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix2038 = some suffix2041 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix290 = some suffix2041 := by
  have h12 : allH [] run_root_8 suffix2041 = some suffix2041 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_5.v).add T3_9.v).add v.v) T1_7 T2_5 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix2041 = some suffix2050 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix2050 = some suffix2050 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix2050 = some suffix2051 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix2051 = some suffix2052 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix2052 = some suffix2054 := by decide +kernel

private noncomputable def run_root_9_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_9.v).add T4_5.v).add v.v) T1_7 T2_5 T3_9 T4_5 v

private theorem ok_root_9_5_0 : run_root_9_5 T5_0 suffix2054 = some suffix2054 := by decide +kernel

private theorem ok_root_9_5_1 : run_root_9_5 T5_1 suffix2054 = some suffix2054 := by decide +kernel

private theorem ok_root_9_5_2 : run_root_9_5 T5_2 suffix2054 = some suffix2054 := by decide +kernel

private theorem ok_root_9_5_3 : run_root_9_5 T5_3 suffix2054 = some suffix2054 := by decide +kernel

private theorem ok_root_9_5_4 : run_root_9_5 T5_4 suffix2054 = some suffix2054 := by decide +kernel

private theorem ok_root_9_5_5 : run_root_9_5 T5_5 suffix2054 = some suffix2054 := by decide +kernel

private theorem ok_root_9_5_6 : run_root_9_5 T5_6 suffix2054 = some suffix2054 := by decide +kernel

private theorem ok_root_9_5_7 : run_root_9_5 T5_7 suffix2054 = some suffix2054 := by decide +kernel

private theorem ok_root_9_5_8 : run_root_9_5 T5_8 suffix2054 = some suffix2054 := by decide +kernel

private theorem ok_root_9_5_9 : run_root_9_5 T5_9 suffix2054 = some suffix2058 := by decide +kernel

private theorem ok_root_9_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.l T3_9.l T4_5.l T5_10.l suffix2059 = some suffix2059 := by decide +kernel

private theorem ok_root_9_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.l T3_9.l T4_5.l T5_10.r suffix2059 = some suffix2059 := by decide +kernel

private theorem ok_root_9_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.l T3_9.l T4_5.r T5_10.l suffix2059 = some suffix2060 := by decide +kernel

private theorem ok_root_9_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.l T3_9.l T4_5.r T5_10.r suffix2060 = some suffix2060 := by decide +kernel

private theorem ok_root_9_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.l T3_9.r T4_5.l T5_10.l suffix2060 = some suffix2060 := by decide +kernel

private theorem ok_root_9_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.l T3_9.r T4_5.l T5_10.r suffix2060 = some suffix2060 := by decide +kernel

private theorem ok_root_9_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.l T3_9.r T4_5.r T5_10.l suffix2060 = some suffix2060 := by decide +kernel

private theorem ok_root_9_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.l T3_9.r T4_5.r T5_10.r suffix2060 = some suffix2060 := by decide +kernel

private theorem ok_root_9_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.r T3_9.l T4_5.l T5_10.l suffix2060 = some suffix2105 := by decide +kernel

private theorem ok_root_9_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.r T3_9.l T4_5.l T5_10.r suffix2105 = some suffix2141 := by decide +kernel

private theorem ok_root_9_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.r T3_9.l T4_5.r T5_10.l suffix2141 = some suffix2292 := by decide +kernel

private theorem ok_root_9_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.r T3_9.l T4_5.r T5_10.r suffix2292 = some suffix2458 := by decide +kernel

private theorem ok_root_9_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.r T3_9.r T4_5.l T5_10.l suffix2458 = some suffix2458 := by decide +kernel

private theorem ok_root_9_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.r T3_9.r T4_5.l T5_10.r suffix2458 = some suffix2459 := by decide +kernel

private theorem ok_root_9_5_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.r T3_9.r T4_5.r T5_10.l suffix2459 = some suffix2460 := by decide +kernel

private theorem ok_root_9_5_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.r T3_9.r T4_5.r T5_10.r suffix2460 = some suffix2464 := by decide +kernel

private theorem ok_root_9_5_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.l T3_9.l T4_5.l T5_10.l suffix2464 = some suffix2464 := by decide +kernel

private theorem ok_root_9_5_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.l T3_9.l T4_5.l T5_10.r suffix2464 = some suffix2464 := by decide +kernel

private theorem ok_root_9_5_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.l T3_9.l T4_5.r T5_10.l suffix2464 = some suffix2464 := by decide +kernel

private theorem ok_root_9_5_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.l T3_9.l T4_5.r T5_10.r suffix2464 = some suffix2464 := by decide +kernel

private theorem ok_root_9_5_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.l T3_9.r T4_5.l T5_10.l suffix2464 = some suffix2464 := by decide +kernel

private theorem ok_root_9_5_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.l T3_9.r T4_5.l T5_10.r suffix2464 = some suffix2464 := by decide +kernel

private theorem ok_root_9_5_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.l T3_9.r T4_5.r T5_10.l suffix2464 = some suffix2464 := by decide +kernel

private theorem ok_root_9_5_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.l T3_9.r T4_5.r T5_10.r suffix2464 = some suffix2464 := by decide +kernel

private theorem ok_root_9_5_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.r T3_9.l T4_5.l T5_10.l suffix2464 = some suffix2466 := by decide +kernel

private theorem ok_root_9_5_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.r T3_9.l T4_5.l T5_10.r suffix2466 = some suffix2467 := by decide +kernel

private theorem ok_root_9_5_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.r T3_9.l T4_5.r T5_10.l suffix2467 = some suffix2481 := by decide +kernel

private theorem ok_root_9_5_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.r T3_9.l T4_5.r T5_10.r suffix2481 = some suffix2496 := by decide +kernel

private theorem ok_root_9_5_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.r T3_9.r T4_5.l T5_10.l suffix2496 = some suffix2496 := by decide +kernel

private theorem ok_root_9_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.r T3_9.r T4_5.l T5_10.r suffix2496 = some suffix2496 := by decide +kernel

private theorem ok_root_9_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.r T3_9.r T4_5.r T5_10.l suffix2496 = some suffix2497 := by decide +kernel

private theorem ok_root_9_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.r T3_9.r T4_5.r T5_10.r suffix2497 = some suffix2500 := by decide +kernel

private theorem ok_root_9_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_9.v).add T4_5.v).add T5_10.v) T1_7 T2_5 T3_9 T4_5 T5_10 suffix2058 = some suffix2500 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_5 T3_9 T4_5 T5_10 suffix2059 = some suffix2500
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2059)
            · exact ok_root_9_5_10_b0
            · exact ok_root_9_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
            · exact ok_root_9_5_10_b2
            · exact ok_root_9_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
            · exact ok_root_9_5_10_b4
            · exact ok_root_9_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
            · exact ok_root_9_5_10_b6
            · exact ok_root_9_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2458)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2105)
            · exact ok_root_9_5_10_b8
            · exact ok_root_9_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
            · exact ok_root_9_5_10_b10
            · exact ok_root_9_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2458)
            · exact ok_root_9_5_10_b12
            · exact ok_root_9_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
            · exact ok_root_9_5_10_b14
            · exact ok_root_9_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
            · exact ok_root_9_5_10_b16
            · exact ok_root_9_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
            · exact ok_root_9_5_10_b18
            · exact ok_root_9_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
            · exact ok_root_9_5_10_b20
            · exact ok_root_9_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
            · exact ok_root_9_5_10_b22
            · exact ok_root_9_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2466)
            · exact ok_root_9_5_10_b24
            · exact ok_root_9_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2481)
            · exact ok_root_9_5_10_b26
            · exact ok_root_9_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
            · exact ok_root_9_5_10_b28
            · exact ok_root_9_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2497)
            · exact ok_root_9_5_10_b30
            · exact ok_root_9_5_10_b31

private theorem ok_root_9_5_11 : run_root_9_5 T5_11 suffix2500 = some suffix2505 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix2054 = some suffix2505 := by
  have h12 : allH [] run_root_9_5 suffix2505 = some suffix2505 := rfl
  have h11 := prepend (f := run_root_9_5) ok_root_9_5_11 h12
  have h10 := prepend (f := run_root_9_5) ok_root_9_5_10 h11
  have h9 := prepend (f := run_root_9_5) ok_root_9_5_9 h10
  have h8 := prepend (f := run_root_9_5) ok_root_9_5_8 h9
  have h7 := prepend (f := run_root_9_5) ok_root_9_5_7 h8
  have h6 := prepend (f := run_root_9_5) ok_root_9_5_6 h7
  have h5 := prepend (f := run_root_9_5) ok_root_9_5_5 h6
  have h4 := prepend (f := run_root_9_5) ok_root_9_5_4 h5
  have h3 := prepend (f := run_root_9_5) ok_root_9_5_3 h4
  have h2 := prepend (f := run_root_9_5) ok_root_9_5_2 h3
  have h1 := prepend (f := run_root_9_5) ok_root_9_5_1 h2
  have h0 := prepend (f := run_root_9_5) ok_root_9_5_0 h1
  exact h0

private theorem ok_root_9_6 : run_root_9 T4_6 suffix2505 = some suffix2544 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix2544 = some suffix2545 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix2545 = some suffix2545 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix2545 = some suffix2545 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix2545 = some suffix2552 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix2552 = some suffix2663 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix2041 = some suffix2663 := by
  have h12 : allH [] run_root_9 suffix2663 = some suffix2663 := rfl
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

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_5.v).add T3_10.v).add v.v) T1_7 T2_5 T3_10 v L5

private noncomputable def run_root_10_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_10.v).add T4_0.v).add v.v) T1_7 T2_5 T3_10 T4_0 v

private theorem ok_root_10_0_0 : run_root_10_0 T5_0 suffix2663 = some suffix2663 := by decide +kernel

private theorem ok_root_10_0_1 : run_root_10_0 T5_1 suffix2663 = some suffix2663 := by decide +kernel

private theorem ok_root_10_0_2 : run_root_10_0 T5_2 suffix2663 = some suffix2663 := by decide +kernel

private theorem ok_root_10_0_3 : run_root_10_0 T5_3 suffix2663 = some suffix2663 := by decide +kernel

private theorem ok_root_10_0_4 : run_root_10_0 T5_4 suffix2663 = some suffix2663 := by decide +kernel

private theorem ok_root_10_0_5 : run_root_10_0 T5_5 suffix2663 = some suffix2663 := by decide +kernel

private theorem ok_root_10_0_6 : run_root_10_0 T5_6 suffix2663 = some suffix2663 := by decide +kernel

private theorem ok_root_10_0_7 : run_root_10_0 T5_7 suffix2663 = some suffix2664 := by decide +kernel

private theorem ok_root_10_0_8 : run_root_10_0 T5_8 suffix2664 = some suffix2766 := by decide +kernel

private theorem ok_root_10_0_9 : run_root_10_0 T5_9 suffix2766 = some suffix2947 := by decide +kernel

private theorem ok_root_10_0_10 : run_root_10_0 T5_10 suffix2947 = some suffix2951 := by decide +kernel

private theorem ok_root_10_0_11 : run_root_10_0 T5_11 suffix2951 = some suffix2952 := by decide +kernel

private theorem ok_root_10_0 : run_root_10 T4_0 suffix2663 = some suffix2952 := by
  have h12 : allH [] run_root_10_0 suffix2952 = some suffix2952 := rfl
  have h11 := prepend (f := run_root_10_0) ok_root_10_0_11 h12
  have h10 := prepend (f := run_root_10_0) ok_root_10_0_10 h11
  have h9 := prepend (f := run_root_10_0) ok_root_10_0_9 h10
  have h8 := prepend (f := run_root_10_0) ok_root_10_0_8 h9
  have h7 := prepend (f := run_root_10_0) ok_root_10_0_7 h8
  have h6 := prepend (f := run_root_10_0) ok_root_10_0_6 h7
  have h5 := prepend (f := run_root_10_0) ok_root_10_0_5 h6
  have h4 := prepend (f := run_root_10_0) ok_root_10_0_4 h5
  have h3 := prepend (f := run_root_10_0) ok_root_10_0_3 h4
  have h2 := prepend (f := run_root_10_0) ok_root_10_0_2 h3
  have h1 := prepend (f := run_root_10_0) ok_root_10_0_1 h2
  have h0 := prepend (f := run_root_10_0) ok_root_10_0_0 h1
  exact h0

private theorem ok_root_10_1 : run_root_10 T4_1 suffix2952 = some suffix2957 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix2957 = some suffix2959 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix2959 = some suffix2959 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix2959 = some suffix2959 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix2959 = some suffix2960 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix2960 = some suffix2963 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix2963 = some suffix2965 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix2965 = some suffix2966 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix2966 = some suffix2968 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix2968 = some suffix3019 := by decide +kernel

private noncomputable def run_root_10_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_10.v).add T4_11.v).add v.v) T1_7 T2_5 T3_10 T4_11 v

private theorem ok_root_10_11_0 : run_root_10_11 T5_0 suffix3019 = some suffix3019 := by decide +kernel

private theorem ok_root_10_11_1 : run_root_10_11 T5_1 suffix3019 = some suffix3019 := by decide +kernel

private theorem ok_root_10_11_2 : run_root_10_11 T5_2 suffix3019 = some suffix3019 := by decide +kernel

private theorem ok_root_10_11_3 : run_root_10_11 T5_3 suffix3019 = some suffix3019 := by decide +kernel

private theorem ok_root_10_11_4 : run_root_10_11 T5_4 suffix3019 = some suffix3019 := by decide +kernel

private theorem ok_root_10_11_5 : run_root_10_11 T5_5 suffix3019 = some suffix3019 := by decide +kernel

private theorem ok_root_10_11_6 : run_root_10_11 T5_6 suffix3019 = some suffix3019 := by decide +kernel

private theorem ok_root_10_11_7 : run_root_10_11 T5_7 suffix3019 = some suffix3028 := by decide +kernel

private theorem ok_root_10_11_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_5.l T3_10.l T4_11.l T5_8.l suffix3029 = some suffix3128 := by decide +kernel

private theorem ok_root_10_11_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.l suffix3129 = some suffix3130 := by decide +kernel

private theorem ok_root_10_11_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.r suffix3130 = some suffix3131 := by decide +kernel

private theorem ok_root_10_11_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.l suffix3131 = some suffix3132 := by decide +kernel

private theorem ok_root_10_11_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.r suffix3132 = some suffix3133 := by decide +kernel

private theorem ok_root_10_11_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.l suffix3133 = some suffix3134 := by decide +kernel

private theorem ok_root_10_11_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.r suffix3134 = some suffix3135 := by decide +kernel

private theorem ok_root_10_11_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.l suffix3135 = some suffix3156 := by decide +kernel

private theorem ok_root_10_11_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.r suffix3156 = some suffix3180 := by decide +kernel

private theorem ok_root_10_11_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.l suffix3180 = some suffix3181 := by decide +kernel

private theorem ok_root_10_11_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.r suffix3181 = some suffix3182 := by decide +kernel

private theorem ok_root_10_11_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.l suffix3182 = some suffix3215 := by decide +kernel

private theorem ok_root_10_11_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.r suffix3215 = some suffix3247 := by decide +kernel

private theorem ok_root_10_11_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.l suffix3247 = some suffix3280 := by decide +kernel

private theorem ok_root_10_11_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.r suffix3280 = some suffix3307 := by decide +kernel

private theorem ok_root_10_11_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.l suffix3307 = some suffix3340 := by decide +kernel

private theorem ok_root_10_11_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.r suffix3340 = some suffix3373 := by decide +kernel

private theorem ok_root_10_11_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.l suffix3373 = some suffix3374 := by decide +kernel

private theorem ok_root_10_11_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.r suffix3374 = some suffix3374 := by decide +kernel

private theorem ok_root_10_11_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.l suffix3374 = some suffix3375 := by decide +kernel

private theorem ok_root_10_11_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.r suffix3375 = some suffix3376 := by decide +kernel

private theorem ok_root_10_11_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.l suffix3376 = some suffix3377 := by decide +kernel

private theorem ok_root_10_11_8_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.r suffix3377 = some suffix3378 := by decide +kernel

private theorem ok_root_10_11_8_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.l suffix3378 = some suffix3379 := by decide +kernel

private theorem ok_root_10_11_8_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.r suffix3379 = some suffix3380 := by decide +kernel

private theorem ok_root_10_11_8_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.l suffix3380 = some suffix3381 := by decide +kernel

private theorem ok_root_10_11_8_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.r suffix3381 = some suffix3382 := by decide +kernel

private theorem ok_root_10_11_8_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.l suffix3382 = some suffix3383 := by decide +kernel

private theorem ok_root_10_11_8_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.r suffix3383 = some suffix3384 := by decide +kernel

private theorem ok_root_10_11_8_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.l suffix3384 = some suffix3385 := by decide +kernel

private theorem ok_root_10_11_8_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.r suffix3385 = some suffix3386 := by decide +kernel

private theorem ok_root_10_11_8_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.l suffix3386 = some suffix3409 := by decide +kernel

private theorem ok_root_10_11_8_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.r suffix3409 = some suffix3438 := by decide +kernel

private theorem ok_root_10_11_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_5.l T3_10.l T4_11.l T5_8.r suffix3128 = some suffix3438 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.l T3_10.l T4_11.l T5_8.r suffix3129 = some suffix3438
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3180)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3133)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
            · exact ok_root_10_11_8_b1_b0
            · exact ok_root_10_11_8_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3132)
            · exact ok_root_10_11_8_b1_b2
            · exact ok_root_10_11_8_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3134)
            · exact ok_root_10_11_8_b1_b4
            · exact ok_root_10_11_8_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3156)
            · exact ok_root_10_11_8_b1_b6
            · exact ok_root_10_11_8_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3181)
            · exact ok_root_10_11_8_b1_b8
            · exact ok_root_10_11_8_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3215)
            · exact ok_root_10_11_8_b1_b10
            · exact ok_root_10_11_8_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
            · exact ok_root_10_11_8_b1_b12
            · exact ok_root_10_11_8_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
            · exact ok_root_10_11_8_b1_b14
            · exact ok_root_10_11_8_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3380)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3376)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
            · exact ok_root_10_11_8_b1_b16
            · exact ok_root_10_11_8_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3375)
            · exact ok_root_10_11_8_b1_b18
            · exact ok_root_10_11_8_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3377)
            · exact ok_root_10_11_8_b1_b20
            · exact ok_root_10_11_8_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3379)
            · exact ok_root_10_11_8_b1_b22
            · exact ok_root_10_11_8_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3384)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3381)
            · exact ok_root_10_11_8_b1_b24
            · exact ok_root_10_11_8_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3383)
            · exact ok_root_10_11_8_b1_b26
            · exact ok_root_10_11_8_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3385)
            · exact ok_root_10_11_8_b1_b28
            · exact ok_root_10_11_8_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
            · exact ok_root_10_11_8_b1_b30
            · exact ok_root_10_11_8_b1_b31

private theorem ok_root_10_11_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_5.l T3_10.l T4_11.r T5_8.l suffix3438 = some suffix3473 := by decide +kernel

private theorem ok_root_10_11_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_5.l T3_10.l T4_11.r T5_8.r suffix3473 = some suffix3710 := by decide +kernel

private theorem ok_root_10_11_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_5.l T3_10.r T4_11.l T5_8.l suffix3710 = some suffix3725 := by decide +kernel

private theorem ok_root_10_11_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_5.l T3_10.r T4_11.l T5_8.r suffix3725 = some suffix3861 := by decide +kernel

private theorem ok_root_10_11_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_5.l T3_10.r T4_11.r T5_8.l suffix3861 = some suffix3870 := by decide +kernel

private theorem ok_root_10_11_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_5.l T3_10.r T4_11.r T5_8.r suffix3870 = some suffix3989 := by decide +kernel

private theorem ok_root_10_11_8_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.l suffix3990 = some suffix3991 := by decide +kernel

private theorem ok_root_10_11_8_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.r suffix3991 = some suffix3992 := by decide +kernel

private theorem ok_root_10_11_8_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.l suffix3992 = some suffix4011 := by decide +kernel

private theorem ok_root_10_11_8_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.r suffix4011 = some suffix4044 := by decide +kernel

private theorem ok_root_10_11_8_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.l suffix4044 = some suffix4051 := by decide +kernel

private theorem ok_root_10_11_8_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.r suffix4051 = some suffix4082 := by decide +kernel

private theorem ok_root_10_11_8_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.l suffix4082 = some suffix4099 := by decide +kernel

private theorem ok_root_10_11_8_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.r suffix4099 = some suffix4132 := by decide +kernel

private theorem ok_root_10_11_8_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.l T5_8.l.l suffix4132 = some suffix4133 := by decide +kernel

private theorem ok_root_10_11_8_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.l T5_8.l.r suffix4133 = some suffix4134 := by decide +kernel

private theorem ok_root_10_11_8_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.r T5_8.l.l suffix4134 = some suffix4147 := by decide +kernel

private theorem ok_root_10_11_8_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.r T5_8.l.r suffix4147 = some suffix4179 := by decide +kernel

private theorem ok_root_10_11_8_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.l T5_8.l.l suffix4179 = some suffix4185 := by decide +kernel

private theorem ok_root_10_11_8_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.l T5_8.l.r suffix4185 = some suffix4212 := by decide +kernel

private theorem ok_root_10_11_8_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.r T5_8.l.l suffix4212 = some suffix4233 := by decide +kernel

private theorem ok_root_10_11_8_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.r T5_8.l.r suffix4233 = some suffix4266 := by decide +kernel

private theorem ok_root_10_11_8_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.l suffix4266 = some suffix4266 := by decide +kernel

private theorem ok_root_10_11_8_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.r suffix4266 = some suffix4267 := by decide +kernel

private theorem ok_root_10_11_8_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.l suffix4267 = some suffix4268 := by decide +kernel

private theorem ok_root_10_11_8_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.r suffix4268 = some suffix4269 := by decide +kernel

private theorem ok_root_10_11_8_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.l suffix4269 = some suffix4269 := by decide +kernel

private theorem ok_root_10_11_8_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.r suffix4269 = some suffix4270 := by decide +kernel

private theorem ok_root_10_11_8_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.l suffix4270 = some suffix4271 := by decide +kernel

private theorem ok_root_10_11_8_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.r suffix4271 = some suffix4290 := by decide +kernel

private theorem ok_root_10_11_8_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.l.l T5_8.l.l suffix4290 = some suffix4290 := by decide +kernel

private theorem ok_root_10_11_8_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.l.l T5_8.l.r suffix4290 = some suffix4291 := by decide +kernel

private theorem ok_root_10_11_8_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.l.r T5_8.l.l suffix4291 = some suffix4292 := by decide +kernel

private theorem ok_root_10_11_8_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.l.r T5_8.l.r suffix4292 = some suffix4293 := by decide +kernel

private theorem ok_root_10_11_8_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.l.l T5_8.l.l suffix4293 = some suffix4293 := by decide +kernel

private theorem ok_root_10_11_8_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.l.l T5_8.l.r suffix4293 = some suffix4294 := by decide +kernel

private theorem ok_root_10_11_8_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.l.r T5_8.l.l suffix4294 = some suffix4295 := by decide +kernel

private theorem ok_root_10_11_8_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.l.r T5_8.l.r suffix4295 = some suffix4315 := by decide +kernel

private theorem ok_root_10_11_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_5.r T3_10.l T4_11.l T5_8.l suffix3989 = some suffix4315 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_10.l T4_11.l T5_8.l suffix3990 = some suffix4315
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4266)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4132)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3991)
            · exact ok_root_10_11_8_b8_b0
            · exact ok_root_10_11_8_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
            · exact ok_root_10_11_8_b8_b2
            · exact ok_root_10_11_8_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4051)
            · exact ok_root_10_11_8_b8_b4
            · exact ok_root_10_11_8_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4099)
            · exact ok_root_10_11_8_b8_b6
            · exact ok_root_10_11_8_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4133)
            · exact ok_root_10_11_8_b8_b8
            · exact ok_root_10_11_8_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4147)
            · exact ok_root_10_11_8_b8_b10
            · exact ok_root_10_11_8_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4185)
            · exact ok_root_10_11_8_b8_b12
            · exact ok_root_10_11_8_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4233)
            · exact ok_root_10_11_8_b8_b14
            · exact ok_root_10_11_8_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4290)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4269)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4266)
            · exact ok_root_10_11_8_b8_b16
            · exact ok_root_10_11_8_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
            · exact ok_root_10_11_8_b8_b18
            · exact ok_root_10_11_8_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4269)
            · exact ok_root_10_11_8_b8_b20
            · exact ok_root_10_11_8_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4271)
            · exact ok_root_10_11_8_b8_b22
            · exact ok_root_10_11_8_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4293)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4290)
            · exact ok_root_10_11_8_b8_b24
            · exact ok_root_10_11_8_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4292)
            · exact ok_root_10_11_8_b8_b26
            · exact ok_root_10_11_8_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4293)
            · exact ok_root_10_11_8_b8_b28
            · exact ok_root_10_11_8_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4295)
            · exact ok_root_10_11_8_b8_b30
            · exact ok_root_10_11_8_b8_b31

private theorem ok_root_10_11_8_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.l T5_8.r.l suffix4316 = some suffix4317 := by decide +kernel

private theorem ok_root_10_11_8_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.l T5_8.r.r suffix4317 = some suffix4318 := by decide +kernel

private theorem ok_root_10_11_8_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.r T5_8.r.l suffix4318 = some suffix4351 := by decide +kernel

private theorem ok_root_10_11_8_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.r T5_8.r.r suffix4351 = some suffix4384 := by decide +kernel

private theorem ok_root_10_11_8_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.l T5_8.r.l suffix4384 = some suffix4417 := by decide +kernel

private theorem ok_root_10_11_8_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.l T5_8.r.r suffix4417 = some suffix4450 := by decide +kernel

private theorem ok_root_10_11_8_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.r T5_8.r.l suffix4450 = some suffix4483 := by decide +kernel

private theorem ok_root_10_11_8_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.r T5_8.r.r suffix4483 = some suffix4516 := by decide +kernel

private theorem ok_root_10_11_8_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.l T5_8.r.l suffix4516 = some suffix4517 := by decide +kernel

private theorem ok_root_10_11_8_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.l T5_8.r.r suffix4517 = some suffix4518 := by decide +kernel

private theorem ok_root_10_11_8_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.r T5_8.r.l suffix4518 = some suffix4551 := by decide +kernel

private theorem ok_root_10_11_8_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.r T5_8.r.r suffix4551 = some suffix4584 := by decide +kernel

private theorem ok_root_10_11_8_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.l T5_8.r.l suffix4584 = some suffix4617 := by decide +kernel

private theorem ok_root_10_11_8_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.l T5_8.r.r suffix4617 = some suffix4649 := by decide +kernel

private theorem ok_root_10_11_8_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.r T5_8.r.l suffix4649 = some suffix4682 := by decide +kernel

private theorem ok_root_10_11_8_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.r T5_8.r.r suffix4682 = some suffix4715 := by decide +kernel

private theorem ok_root_10_11_8_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.l T5_8.r.l suffix4715 = some suffix4716 := by decide +kernel

private theorem ok_root_10_11_8_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.l T5_8.r.r suffix4716 = some suffix4717 := by decide +kernel

private theorem ok_root_10_11_8_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.r T5_8.r.l suffix4717 = some suffix4747 := by decide +kernel

private theorem ok_root_10_11_8_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.r T5_8.r.r suffix4747 = some suffix4748 := by decide +kernel

private theorem ok_root_10_11_8_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.l T5_8.r.l suffix4748 = some suffix4749 := by decide +kernel

private theorem ok_root_10_11_8_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.l T5_8.r.r suffix4749 = some suffix4750 := by decide +kernel

private theorem ok_root_10_11_8_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.r T5_8.r.l suffix4750 = some suffix4783 := by decide +kernel

private theorem ok_root_10_11_8_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.r T5_8.r.r suffix4783 = some suffix4816 := by decide +kernel

private theorem ok_root_10_11_8_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.l.l T5_8.r.l suffix4816 = some suffix4817 := by decide +kernel

private theorem ok_root_10_11_8_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.l.l T5_8.r.r suffix4817 = some suffix4818 := by decide +kernel

private theorem ok_root_10_11_8_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.l.r T5_8.r.l suffix4818 = some suffix4846 := by decide +kernel

private theorem ok_root_10_11_8_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.l.r T5_8.r.r suffix4846 = some suffix4847 := by decide +kernel

private theorem ok_root_10_11_8_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.l.l T5_8.r.l suffix4847 = some suffix4848 := by decide +kernel

private theorem ok_root_10_11_8_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.l.l T5_8.r.r suffix4848 = some suffix4849 := by decide +kernel

private theorem ok_root_10_11_8_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.l.r T5_8.r.l suffix4849 = some suffix4882 := by decide +kernel

private theorem ok_root_10_11_8_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.l.r T5_8.r.r suffix4882 = some suffix4915 := by decide +kernel

private theorem ok_root_10_11_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_5.r T3_10.l T4_11.l T5_8.r suffix4315 = some suffix4915 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_10.l T4_11.l T5_8.r suffix4316 = some suffix4915
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4715)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4516)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4384)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4317)
            · exact ok_root_10_11_8_b9_b0
            · exact ok_root_10_11_8_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4351)
            · exact ok_root_10_11_8_b9_b2
            · exact ok_root_10_11_8_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4417)
            · exact ok_root_10_11_8_b9_b4
            · exact ok_root_10_11_8_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4483)
            · exact ok_root_10_11_8_b9_b6
            · exact ok_root_10_11_8_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4584)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4517)
            · exact ok_root_10_11_8_b9_b8
            · exact ok_root_10_11_8_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4551)
            · exact ok_root_10_11_8_b9_b10
            · exact ok_root_10_11_8_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4617)
            · exact ok_root_10_11_8_b9_b12
            · exact ok_root_10_11_8_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4682)
            · exact ok_root_10_11_8_b9_b14
            · exact ok_root_10_11_8_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4816)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4748)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4716)
            · exact ok_root_10_11_8_b9_b16
            · exact ok_root_10_11_8_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4747)
            · exact ok_root_10_11_8_b9_b18
            · exact ok_root_10_11_8_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4750)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4749)
            · exact ok_root_10_11_8_b9_b20
            · exact ok_root_10_11_8_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4783)
            · exact ok_root_10_11_8_b9_b22
            · exact ok_root_10_11_8_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4817)
            · exact ok_root_10_11_8_b9_b24
            · exact ok_root_10_11_8_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4846)
            · exact ok_root_10_11_8_b9_b26
            · exact ok_root_10_11_8_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
            · exact ok_root_10_11_8_b9_b28
            · exact ok_root_10_11_8_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4882)
            · exact ok_root_10_11_8_b9_b30
            · exact ok_root_10_11_8_b9_b31

private theorem ok_root_10_11_8_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.l T5_8.l.l suffix4916 = some suffix4917 := by decide +kernel

private theorem ok_root_10_11_8_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.l T5_8.l.r suffix4917 = some suffix4949 := by decide +kernel

private theorem ok_root_10_11_8_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.r T5_8.l.l suffix4949 = some suffix4949 := by decide +kernel

private theorem ok_root_10_11_8_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.r T5_8.l.r suffix4949 = some suffix4950 := by decide +kernel

private theorem ok_root_10_11_8_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.l T5_8.l.l suffix4950 = some suffix4959 := by decide +kernel

private theorem ok_root_10_11_8_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.l T5_8.l.r suffix4959 = some suffix4992 := by decide +kernel

private theorem ok_root_10_11_8_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.r T5_8.l.l suffix4992 = some suffix4992 := by decide +kernel

private theorem ok_root_10_11_8_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.r T5_8.l.r suffix4992 = some suffix5005 := by decide +kernel

private theorem ok_root_10_11_8_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.l T5_8.l.l suffix5005 = some suffix5006 := by decide +kernel

private theorem ok_root_10_11_8_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.l T5_8.l.r suffix5006 = some suffix5039 := by decide +kernel

private theorem ok_root_10_11_8_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.r T5_8.l.l suffix5039 = some suffix5040 := by decide +kernel

private theorem ok_root_10_11_8_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.r T5_8.l.r suffix5040 = some suffix5041 := by decide +kernel

private theorem ok_root_10_11_8_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.l T5_8.l.l suffix5041 = some suffix5059 := by decide +kernel

private theorem ok_root_10_11_8_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.l T5_8.l.r suffix5059 = some suffix5092 := by decide +kernel

private theorem ok_root_10_11_8_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.r T5_8.l.l suffix5092 = some suffix5093 := by decide +kernel

private theorem ok_root_10_11_8_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.r T5_8.l.r suffix5093 = some suffix5118 := by decide +kernel

private theorem ok_root_10_11_8_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.l T5_8.l.l suffix5118 = some suffix5119 := by decide +kernel

private theorem ok_root_10_11_8_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.l T5_8.l.r suffix5119 = some suffix5134 := by decide +kernel

private theorem ok_root_10_11_8_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.r T5_8.l.l suffix5134 = some suffix5134 := by decide +kernel

private theorem ok_root_10_11_8_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.r T5_8.l.r suffix5134 = some suffix5136 := by decide +kernel

private theorem ok_root_10_11_8_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.l T5_8.l.l suffix5136 = some suffix5137 := by decide +kernel

private theorem ok_root_10_11_8_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.l T5_8.l.r suffix5137 = some suffix5158 := by decide +kernel

private theorem ok_root_10_11_8_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.r T5_8.l.l suffix5158 = some suffix5158 := by decide +kernel

private theorem ok_root_10_11_8_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.r T5_8.l.r suffix5158 = some suffix5161 := by decide +kernel

private theorem ok_root_10_11_8_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.l T5_8.l.l suffix5161 = some suffix5162 := by decide +kernel

private theorem ok_root_10_11_8_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.l T5_8.l.r suffix5162 = some suffix5183 := by decide +kernel

private theorem ok_root_10_11_8_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.r T5_8.l.l suffix5183 = some suffix5183 := by decide +kernel

private theorem ok_root_10_11_8_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.r T5_8.l.r suffix5183 = some suffix5190 := by decide +kernel

private theorem ok_root_10_11_8_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.l T5_8.l.l suffix5190 = some suffix5191 := by decide +kernel

private theorem ok_root_10_11_8_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.l T5_8.l.r suffix5191 = some suffix5216 := by decide +kernel

private theorem ok_root_10_11_8_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.r T5_8.l.l suffix5216 = some suffix5217 := by decide +kernel

private theorem ok_root_10_11_8_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.r T5_8.l.r suffix5217 = some suffix5236 := by decide +kernel

private theorem ok_root_10_11_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_5.r T3_10.l T4_11.r T5_8.l suffix4915 = some suffix5236 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_10.l T4_11.r T5_8.l suffix4916 = some suffix5236
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5118)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5005)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4950)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4917)
            · exact ok_root_10_11_8_b10_b0
            · exact ok_root_10_11_8_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
            · exact ok_root_10_11_8_b10_b2
            · exact ok_root_10_11_8_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4959)
            · exact ok_root_10_11_8_b10_b4
            · exact ok_root_10_11_8_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4992)
            · exact ok_root_10_11_8_b10_b6
            · exact ok_root_10_11_8_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
            · exact ok_root_10_11_8_b10_b8
            · exact ok_root_10_11_8_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5040)
            · exact ok_root_10_11_8_b10_b10
            · exact ok_root_10_11_8_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5059)
            · exact ok_root_10_11_8_b10_b12
            · exact ok_root_10_11_8_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5093)
            · exact ok_root_10_11_8_b10_b14
            · exact ok_root_10_11_8_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5161)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
            · exact ok_root_10_11_8_b10_b16
            · exact ok_root_10_11_8_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5134)
            · exact ok_root_10_11_8_b10_b18
            · exact ok_root_10_11_8_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5137)
            · exact ok_root_10_11_8_b10_b20
            · exact ok_root_10_11_8_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5158)
            · exact ok_root_10_11_8_b10_b22
            · exact ok_root_10_11_8_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5190)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5162)
            · exact ok_root_10_11_8_b10_b24
            · exact ok_root_10_11_8_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
            · exact ok_root_10_11_8_b10_b26
            · exact ok_root_10_11_8_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5191)
            · exact ok_root_10_11_8_b10_b28
            · exact ok_root_10_11_8_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5217)
            · exact ok_root_10_11_8_b10_b30
            · exact ok_root_10_11_8_b10_b31

private theorem ok_root_10_11_8_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.l T5_8.r.l suffix5237 = some suffix5270 := by decide +kernel

private theorem ok_root_10_11_8_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.l T5_8.r.r suffix5270 = some suffix5303 := by decide +kernel

private theorem ok_root_10_11_8_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.r T5_8.r.l suffix5303 = some suffix5320 := by decide +kernel

private theorem ok_root_10_11_8_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.r T5_8.r.r suffix5320 = some suffix5341 := by decide +kernel

private theorem ok_root_10_11_8_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.l T5_8.r.l suffix5341 = some suffix5374 := by decide +kernel

private theorem ok_root_10_11_8_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.l T5_8.r.r suffix5374 = some suffix5407 := by decide +kernel

private theorem ok_root_10_11_8_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.r T5_8.r.l suffix5407 = some suffix5436 := by decide +kernel

private theorem ok_root_10_11_8_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.r T5_8.r.r suffix5436 = some suffix5469 := by decide +kernel

private theorem ok_root_10_11_8_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.l T5_8.r.l suffix5469 = some suffix5502 := by decide +kernel

private theorem ok_root_10_11_8_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.l T5_8.r.r suffix5502 = some suffix5535 := by decide +kernel

private theorem ok_root_10_11_8_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.r T5_8.r.l suffix5535 = some suffix5561 := by decide +kernel

private theorem ok_root_10_11_8_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.r T5_8.r.r suffix5561 = some suffix5562 := by decide +kernel

private theorem ok_root_10_11_8_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.l T5_8.r.l suffix5562 = some suffix5595 := by decide +kernel

private theorem ok_root_10_11_8_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.l T5_8.r.r suffix5595 = some suffix5628 := by decide +kernel

private theorem ok_root_10_11_8_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.r T5_8.r.l suffix5628 = some suffix5661 := by decide +kernel

private theorem ok_root_10_11_8_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.r T5_8.r.r suffix5661 = some suffix5694 := by decide +kernel

private theorem ok_root_10_11_8_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.l T5_8.r.l suffix5694 = some suffix5724 := by decide +kernel

private theorem ok_root_10_11_8_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.l T5_8.r.r suffix5724 = some suffix5757 := by decide +kernel

private theorem ok_root_10_11_8_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.r T5_8.r.l suffix5757 = some suffix5765 := by decide +kernel

private theorem ok_root_10_11_8_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.r T5_8.r.r suffix5765 = some suffix5784 := by decide +kernel

private theorem ok_root_10_11_8_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.l T5_8.r.l suffix5784 = some suffix5817 := by decide +kernel

private theorem ok_root_10_11_8_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.l T5_8.r.r suffix5817 = some suffix5850 := by decide +kernel

private theorem ok_root_10_11_8_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.r T5_8.r.l suffix5850 = some suffix5876 := by decide +kernel

private theorem ok_root_10_11_8_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.r T5_8.r.r suffix5876 = some suffix5909 := by decide +kernel

private theorem ok_root_10_11_8_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.l T5_8.r.l suffix5909 = some suffix5942 := by decide +kernel

private theorem ok_root_10_11_8_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.l T5_8.r.r suffix5942 = some suffix5975 := by decide +kernel

private theorem ok_root_10_11_8_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.r T5_8.r.l suffix5975 = some suffix6002 := by decide +kernel

private theorem ok_root_10_11_8_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.r T5_8.r.r suffix6002 = some suffix6030 := by decide +kernel

private theorem ok_root_10_11_8_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.l T5_8.r.l suffix6030 = some suffix6063 := by decide +kernel

private theorem ok_root_10_11_8_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.l T5_8.r.r suffix6063 = some suffix6096 := by decide +kernel

private theorem ok_root_10_11_8_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.r T5_8.r.l suffix6096 = some suffix6129 := by decide +kernel

private theorem ok_root_10_11_8_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.r T5_8.r.r suffix6129 = some suffix6162 := by decide +kernel

private theorem ok_root_10_11_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_5.r T3_10.l T4_11.r T5_8.r suffix5236 = some suffix6162 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_10.l T4_11.r T5_8.r suffix5237 = some suffix6162
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5694)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5469)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5341)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5270)
            · exact ok_root_10_11_8_b11_b0
            · exact ok_root_10_11_8_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5320)
            · exact ok_root_10_11_8_b11_b2
            · exact ok_root_10_11_8_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5374)
            · exact ok_root_10_11_8_b11_b4
            · exact ok_root_10_11_8_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5436)
            · exact ok_root_10_11_8_b11_b6
            · exact ok_root_10_11_8_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5562)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5535)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5502)
            · exact ok_root_10_11_8_b11_b8
            · exact ok_root_10_11_8_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5561)
            · exact ok_root_10_11_8_b11_b10
            · exact ok_root_10_11_8_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5628)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5595)
            · exact ok_root_10_11_8_b11_b12
            · exact ok_root_10_11_8_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5661)
            · exact ok_root_10_11_8_b11_b14
            · exact ok_root_10_11_8_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5909)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5724)
            · exact ok_root_10_11_8_b11_b16
            · exact ok_root_10_11_8_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5765)
            · exact ok_root_10_11_8_b11_b18
            · exact ok_root_10_11_8_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5817)
            · exact ok_root_10_11_8_b11_b20
            · exact ok_root_10_11_8_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5876)
            · exact ok_root_10_11_8_b11_b22
            · exact ok_root_10_11_8_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6030)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5942)
            · exact ok_root_10_11_8_b11_b24
            · exact ok_root_10_11_8_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6002)
            · exact ok_root_10_11_8_b11_b26
            · exact ok_root_10_11_8_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6063)
            · exact ok_root_10_11_8_b11_b28
            · exact ok_root_10_11_8_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6129)
            · exact ok_root_10_11_8_b11_b30
            · exact ok_root_10_11_8_b11_b31

private theorem ok_root_10_11_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_5.r T3_10.r T4_11.l T5_8.l suffix6162 = some suffix6292 := by decide +kernel

private theorem ok_root_10_11_8_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.l.l T5_8.r.l suffix6293 = some suffix6324 := by decide +kernel

private theorem ok_root_10_11_8_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.l.l T5_8.r.r suffix6324 = some suffix6357 := by decide +kernel

private theorem ok_root_10_11_8_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.l.r T5_8.r.l suffix6357 = some suffix6390 := by decide +kernel

private theorem ok_root_10_11_8_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.l.r T5_8.r.r suffix6390 = some suffix6423 := by decide +kernel

private theorem ok_root_10_11_8_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.l.l T5_8.r.l suffix6423 = some suffix6424 := by decide +kernel

private theorem ok_root_10_11_8_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.l.l T5_8.r.r suffix6424 = some suffix6425 := by decide +kernel

private theorem ok_root_10_11_8_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.l.r T5_8.r.l suffix6425 = some suffix6426 := by decide +kernel

private theorem ok_root_10_11_8_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.l.r T5_8.r.r suffix6426 = some suffix6427 := by decide +kernel

private theorem ok_root_10_11_8_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.l.l T5_8.r.l suffix6427 = some suffix6457 := by decide +kernel

private theorem ok_root_10_11_8_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.l.l T5_8.r.r suffix6457 = some suffix6488 := by decide +kernel

private theorem ok_root_10_11_8_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.l.r T5_8.r.l suffix6488 = some suffix6521 := by decide +kernel

private theorem ok_root_10_11_8_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.l.r T5_8.r.r suffix6521 = some suffix6554 := by decide +kernel

private theorem ok_root_10_11_8_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.l.l T5_8.r.l suffix6554 = some suffix6555 := by decide +kernel

private theorem ok_root_10_11_8_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.l.l T5_8.r.r suffix6555 = some suffix6556 := by decide +kernel

private theorem ok_root_10_11_8_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.l.r T5_8.r.l suffix6556 = some suffix6557 := by decide +kernel

private theorem ok_root_10_11_8_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.l.r T5_8.r.r suffix6557 = some suffix6558 := by decide +kernel

private theorem ok_root_10_11_8_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.l.l T5_8.r.l suffix6558 = some suffix6559 := by decide +kernel

private theorem ok_root_10_11_8_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.l.l T5_8.r.r suffix6559 = some suffix6560 := by decide +kernel

private theorem ok_root_10_11_8_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.l.r T5_8.r.l suffix6560 = some suffix6588 := by decide +kernel

private theorem ok_root_10_11_8_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.l.r T5_8.r.r suffix6588 = some suffix6621 := by decide +kernel

private theorem ok_root_10_11_8_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.l.l T5_8.r.l suffix6621 = some suffix6621 := by decide +kernel

private theorem ok_root_10_11_8_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.l.l T5_8.r.r suffix6621 = some suffix6622 := by decide +kernel

private theorem ok_root_10_11_8_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.l.r T5_8.r.l suffix6622 = some suffix6623 := by decide +kernel

private theorem ok_root_10_11_8_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.l.r T5_8.r.r suffix6623 = some suffix6624 := by decide +kernel

private theorem ok_root_10_11_8_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.r.l T4_11.l.l T5_8.r.l suffix6624 = some suffix6625 := by decide +kernel

private theorem ok_root_10_11_8_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.r.l T4_11.l.l T5_8.r.r suffix6625 = some suffix6626 := by decide +kernel

private theorem ok_root_10_11_8_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.r.l T4_11.l.r T5_8.r.l suffix6626 = some suffix6657 := by decide +kernel

private theorem ok_root_10_11_8_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.r.l T4_11.l.r T5_8.r.r suffix6657 = some suffix6690 := by decide +kernel

private theorem ok_root_10_11_8_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.r.r T4_11.l.l T5_8.r.l suffix6690 = some suffix6690 := by decide +kernel

private theorem ok_root_10_11_8_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.r.r T4_11.l.l T5_8.r.r suffix6690 = some suffix6691 := by decide +kernel

private theorem ok_root_10_11_8_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.r.r T4_11.l.r T5_8.r.l suffix6691 = some suffix6692 := by decide +kernel

private theorem ok_root_10_11_8_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.r.r T4_11.l.r T5_8.r.r suffix6692 = some suffix6693 := by decide +kernel

private theorem ok_root_10_11_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_5.r T3_10.r T4_11.l T5_8.r suffix6292 = some suffix6693 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_10.r T4_11.l T5_8.r suffix6293 = some suffix6693
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6558)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6427)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6324)
            · exact ok_root_10_11_8_b13_b0
            · exact ok_root_10_11_8_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6390)
            · exact ok_root_10_11_8_b13_b2
            · exact ok_root_10_11_8_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6424)
            · exact ok_root_10_11_8_b13_b4
            · exact ok_root_10_11_8_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6426)
            · exact ok_root_10_11_8_b13_b6
            · exact ok_root_10_11_8_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6554)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6457)
            · exact ok_root_10_11_8_b13_b8
            · exact ok_root_10_11_8_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6521)
            · exact ok_root_10_11_8_b13_b10
            · exact ok_root_10_11_8_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6555)
            · exact ok_root_10_11_8_b13_b12
            · exact ok_root_10_11_8_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6557)
            · exact ok_root_10_11_8_b13_b14
            · exact ok_root_10_11_8_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6624)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6559)
            · exact ok_root_10_11_8_b13_b16
            · exact ok_root_10_11_8_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6588)
            · exact ok_root_10_11_8_b13_b18
            · exact ok_root_10_11_8_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6621)
            · exact ok_root_10_11_8_b13_b20
            · exact ok_root_10_11_8_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6623)
            · exact ok_root_10_11_8_b13_b22
            · exact ok_root_10_11_8_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6625)
            · exact ok_root_10_11_8_b13_b24
            · exact ok_root_10_11_8_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6657)
            · exact ok_root_10_11_8_b13_b26
            · exact ok_root_10_11_8_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
            · exact ok_root_10_11_8_b13_b28
            · exact ok_root_10_11_8_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6692)
            · exact ok_root_10_11_8_b13_b30
            · exact ok_root_10_11_8_b13_b31

private theorem ok_root_10_11_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_5.r T3_10.r T4_11.r T5_8.l suffix6693 = some suffix6822 := by decide +kernel

private theorem ok_root_10_11_8_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.l T5_8.r.l suffix6823 = some suffix6856 := by decide +kernel

private theorem ok_root_10_11_8_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.l T5_8.r.r suffix6856 = some suffix6889 := by decide +kernel

private theorem ok_root_10_11_8_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.r T5_8.r.l suffix6889 = some suffix6915 := by decide +kernel

private theorem ok_root_10_11_8_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.r T5_8.r.r suffix6915 = some suffix6948 := by decide +kernel

private theorem ok_root_10_11_8_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.l T5_8.r.l suffix6948 = some suffix6949 := by decide +kernel

private theorem ok_root_10_11_8_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.l T5_8.r.r suffix6949 = some suffix6950 := by decide +kernel

private theorem ok_root_10_11_8_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.r T5_8.r.l suffix6950 = some suffix6951 := by decide +kernel

private theorem ok_root_10_11_8_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.r T5_8.r.r suffix6951 = some suffix6952 := by decide +kernel

private theorem ok_root_10_11_8_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.l T5_8.r.l suffix6952 = some suffix6985 := by decide +kernel

private theorem ok_root_10_11_8_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.l T5_8.r.r suffix6985 = some suffix7018 := by decide +kernel

private theorem ok_root_10_11_8_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.r T5_8.r.l suffix7018 = some suffix7051 := by decide +kernel

private theorem ok_root_10_11_8_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.r T5_8.r.r suffix7051 = some suffix7084 := by decide +kernel

private theorem ok_root_10_11_8_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.l T5_8.r.l suffix7084 = some suffix7085 := by decide +kernel

private theorem ok_root_10_11_8_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.l T5_8.r.r suffix7085 = some suffix7086 := by decide +kernel

private theorem ok_root_10_11_8_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.r T5_8.r.l suffix7086 = some suffix7087 := by decide +kernel

private theorem ok_root_10_11_8_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.r T5_8.r.r suffix7087 = some suffix7088 := by decide +kernel

private theorem ok_root_10_11_8_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.l T5_8.r.l suffix7088 = some suffix7118 := by decide +kernel

private theorem ok_root_10_11_8_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.l T5_8.r.r suffix7118 = some suffix7151 := by decide +kernel

private theorem ok_root_10_11_8_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.r T5_8.r.l suffix7151 = some suffix7168 := by decide +kernel

private theorem ok_root_10_11_8_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.r T5_8.r.r suffix7168 = some suffix7200 := by decide +kernel

private theorem ok_root_10_11_8_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.r.l T5_8.r.l suffix7200 = some suffix7201 := by decide +kernel

private theorem ok_root_10_11_8_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.r.l T5_8.r.r suffix7201 = some suffix7202 := by decide +kernel

private theorem ok_root_10_11_8_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.r.r T5_8.r.l suffix7202 = some suffix7203 := by decide +kernel

private theorem ok_root_10_11_8_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.r.r T5_8.r.r suffix7203 = some suffix7204 := by decide +kernel

private theorem ok_root_10_11_8_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.r.l T4_11.r.l T5_8.r.l suffix7204 = some suffix7237 := by decide +kernel

private theorem ok_root_10_11_8_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.r.l T4_11.r.l T5_8.r.r suffix7237 = some suffix7270 := by decide +kernel

private theorem ok_root_10_11_8_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.r.l T4_11.r.r T5_8.r.l suffix7270 = some suffix7300 := by decide +kernel

private theorem ok_root_10_11_8_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.r.l T4_11.r.r T5_8.r.r suffix7300 = some suffix7333 := by decide +kernel

private theorem ok_root_10_11_8_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.r.r T4_11.r.l T5_8.r.l suffix7333 = some suffix7334 := by decide +kernel

private theorem ok_root_10_11_8_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.r.r T4_11.r.l T5_8.r.r suffix7334 = some suffix7335 := by decide +kernel

private theorem ok_root_10_11_8_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.r.r T3_10.r.r T4_11.r.r T5_8.r.l suffix7335 = some suffix7336 := by decide +kernel

private theorem ok_root_10_11_8_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.r.r T3_10.r.r T4_11.r.r T5_8.r.r suffix7336 = some suffix7337 := by decide +kernel

private theorem ok_root_10_11_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_5.r T3_10.r T4_11.r T5_8.r suffix6822 = some suffix7337 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_10.r T4_11.r T5_8.r suffix6823 = some suffix7337
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7088)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6856)
            · exact ok_root_10_11_8_b15_b0
            · exact ok_root_10_11_8_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6915)
            · exact ok_root_10_11_8_b15_b2
            · exact ok_root_10_11_8_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6949)
            · exact ok_root_10_11_8_b15_b4
            · exact ok_root_10_11_8_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
            · exact ok_root_10_11_8_b15_b6
            · exact ok_root_10_11_8_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6985)
            · exact ok_root_10_11_8_b15_b8
            · exact ok_root_10_11_8_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7051)
            · exact ok_root_10_11_8_b15_b10
            · exact ok_root_10_11_8_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7085)
            · exact ok_root_10_11_8_b15_b12
            · exact ok_root_10_11_8_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7087)
            · exact ok_root_10_11_8_b15_b14
            · exact ok_root_10_11_8_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7118)
            · exact ok_root_10_11_8_b15_b16
            · exact ok_root_10_11_8_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7168)
            · exact ok_root_10_11_8_b15_b18
            · exact ok_root_10_11_8_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7201)
            · exact ok_root_10_11_8_b15_b20
            · exact ok_root_10_11_8_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
            · exact ok_root_10_11_8_b15_b22
            · exact ok_root_10_11_8_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7237)
            · exact ok_root_10_11_8_b15_b24
            · exact ok_root_10_11_8_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7300)
            · exact ok_root_10_11_8_b15_b26
            · exact ok_root_10_11_8_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7334)
            · exact ok_root_10_11_8_b15_b28
            · exact ok_root_10_11_8_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7336)
            · exact ok_root_10_11_8_b15_b30
            · exact ok_root_10_11_8_b15_b31

private theorem ok_root_10_11_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_7.r T2_5.l T3_10.l T4_11.l T5_8.l suffix7337 = some suffix7338 := by decide +kernel

private theorem ok_root_10_11_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_7.r T2_5.l T3_10.l T4_11.l T5_8.r suffix7338 = some suffix7343 := by decide +kernel

private theorem ok_root_10_11_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_7.r T2_5.l T3_10.l T4_11.r T5_8.l suffix7343 = some suffix7344 := by decide +kernel

private theorem ok_root_10_11_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_7.r T2_5.l T3_10.l T4_11.r T5_8.r suffix7344 = some suffix7350 := by decide +kernel

private theorem ok_root_10_11_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_7.r T2_5.l T3_10.r T4_11.l T5_8.l suffix7350 = some suffix7350 := by decide +kernel

private theorem ok_root_10_11_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_7.r T2_5.l T3_10.r T4_11.l T5_8.r suffix7350 = some suffix7351 := by decide +kernel

private theorem ok_root_10_11_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_7.r T2_5.l T3_10.r T4_11.r T5_8.l suffix7351 = some suffix7351 := by decide +kernel

private theorem ok_root_10_11_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_7.r T2_5.l T3_10.r T4_11.r T5_8.r suffix7351 = some suffix7354 := by decide +kernel

private theorem ok_root_10_11_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_7.r T2_5.r T3_10.l T4_11.l T5_8.l suffix7354 = some suffix7355 := by decide +kernel

private theorem ok_root_10_11_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_7.r T2_5.r T3_10.l T4_11.l T5_8.r suffix7355 = some suffix7364 := by decide +kernel

private theorem ok_root_10_11_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_7.r T2_5.r T3_10.l T4_11.r T5_8.l suffix7364 = some suffix7371 := by decide +kernel

private theorem ok_root_10_11_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_7.r T2_5.r T3_10.l T4_11.r T5_8.r suffix7371 = some suffix7604 := by decide +kernel

private theorem ok_root_10_11_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_7.r T2_5.r T3_10.r T4_11.l T5_8.l suffix7604 = some suffix7605 := by decide +kernel

private theorem ok_root_10_11_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_7.r T2_5.r T3_10.r T4_11.l T5_8.r suffix7605 = some suffix7612 := by decide +kernel

private theorem ok_root_10_11_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_7.r T2_5.r T3_10.r T4_11.r T5_8.l suffix7612 = some suffix7615 := by decide +kernel

private theorem ok_root_10_11_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_7.r T2_5.r T3_10.r T4_11.r T5_8.r suffix7615 = some suffix7747 := by decide +kernel

private theorem ok_root_10_11_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_10.v).add T4_11.v).add T5_8.v) T1_7 T2_5 T3_10 T4_11 T5_8 suffix3028 = some suffix7747 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_5 T3_10 T4_11 T5_8 suffix3029 = some suffix7747
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7337)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3989)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
            · exact ok_root_10_11_8_b0
            · exact ok_root_10_11_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
            · exact ok_root_10_11_8_b2
            · exact ok_root_10_11_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3725)
            · exact ok_root_10_11_8_b4
            · exact ok_root_10_11_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3870)
            · exact ok_root_10_11_8_b6
            · exact ok_root_10_11_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6162)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4315)
            · exact ok_root_10_11_8_b8
            · exact ok_root_10_11_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5236)
            · exact ok_root_10_11_8_b10
            · exact ok_root_10_11_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6292)
            · exact ok_root_10_11_8_b12
            · exact ok_root_10_11_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6822)
            · exact ok_root_10_11_8_b14
            · exact ok_root_10_11_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7354)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7338)
            · exact ok_root_10_11_8_b16
            · exact ok_root_10_11_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7344)
            · exact ok_root_10_11_8_b18
            · exact ok_root_10_11_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7350)
            · exact ok_root_10_11_8_b20
            · exact ok_root_10_11_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7351)
            · exact ok_root_10_11_8_b22
            · exact ok_root_10_11_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7355)
            · exact ok_root_10_11_8_b24
            · exact ok_root_10_11_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
            · exact ok_root_10_11_8_b26
            · exact ok_root_10_11_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7605)
            · exact ok_root_10_11_8_b28
            · exact ok_root_10_11_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7615)
            · exact ok_root_10_11_8_b30
            · exact ok_root_10_11_8_b31

private theorem ok_root_10_11_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_5.l T3_10.l T4_11.l T5_9.l suffix7748 = some suffix7822 := by decide +kernel

private theorem ok_root_10_11_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_5.l T3_10.l T4_11.l T5_9.r suffix7822 = some suffix7823 := by decide +kernel

private theorem ok_root_10_11_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_5.l T3_10.l T4_11.r T5_9.l suffix7823 = some suffix7946 := by decide +kernel

private theorem ok_root_10_11_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_5.l T3_10.l T4_11.r T5_9.r suffix7946 = some suffix7947 := by decide +kernel

private theorem ok_root_10_11_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_5.l T3_10.r T4_11.l T5_9.l suffix7947 = some suffix7996 := by decide +kernel

private theorem ok_root_10_11_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_5.l T3_10.r T4_11.l T5_9.r suffix7996 = some suffix7997 := by decide +kernel

private theorem ok_root_10_11_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_5.l T3_10.r T4_11.r T5_9.l suffix7997 = some suffix8128 := by decide +kernel

private theorem ok_root_10_11_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_5.l T3_10.r T4_11.r T5_9.r suffix8128 = some suffix8135 := by decide +kernel

private theorem ok_root_10_11_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_5.r T3_10.l T4_11.l T5_9.l suffix8135 = some suffix8375 := by decide +kernel

private theorem ok_root_10_11_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_5.r T3_10.l T4_11.l T5_9.r suffix8375 = some suffix8376 := by decide +kernel

private theorem ok_root_10_11_9_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.l T5_9.l.l suffix8377 = some suffix8402 := by decide +kernel

private theorem ok_root_10_11_9_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.l T5_9.l.r suffix8402 = some suffix8403 := by decide +kernel

private theorem ok_root_10_11_9_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.r T5_9.l.l suffix8403 = some suffix8404 := by decide +kernel

private theorem ok_root_10_11_9_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.r.r T5_9.l.r suffix8404 = some suffix8405 := by decide +kernel

private theorem ok_root_10_11_9_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.l T5_9.l.l suffix8405 = some suffix8438 := by decide +kernel

private theorem ok_root_10_11_9_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.l T5_9.l.r suffix8438 = some suffix8462 := by decide +kernel

private theorem ok_root_10_11_9_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.r T5_9.l.l suffix8462 = some suffix8493 := by decide +kernel

private theorem ok_root_10_11_9_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.r.r T5_9.l.r suffix8493 = some suffix8504 := by decide +kernel

private theorem ok_root_10_11_9_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.l T5_9.l.l suffix8504 = some suffix8526 := by decide +kernel

private theorem ok_root_10_11_9_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.l T5_9.l.r suffix8526 = some suffix8527 := by decide +kernel

private theorem ok_root_10_11_9_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.r T5_9.l.l suffix8527 = some suffix8528 := by decide +kernel

private theorem ok_root_10_11_9_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.r.r T5_9.l.r suffix8528 = some suffix8528 := by decide +kernel

private theorem ok_root_10_11_9_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.l T5_9.l.l suffix8528 = some suffix8561 := by decide +kernel

private theorem ok_root_10_11_9_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.l T5_9.l.r suffix8561 = some suffix8579 := by decide +kernel

private theorem ok_root_10_11_9_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.r T5_9.l.l suffix8579 = some suffix8604 := by decide +kernel

private theorem ok_root_10_11_9_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.r.r T5_9.l.r suffix8604 = some suffix8611 := by decide +kernel

private theorem ok_root_10_11_9_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.l T5_9.l.l suffix8611 = some suffix8634 := by decide +kernel

private theorem ok_root_10_11_9_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.l T5_9.l.r suffix8634 = some suffix8635 := by decide +kernel

private theorem ok_root_10_11_9_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.r T5_9.l.l suffix8635 = some suffix8646 := by decide +kernel

private theorem ok_root_10_11_9_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.r.r T5_9.l.r suffix8646 = some suffix8647 := by decide +kernel

private theorem ok_root_10_11_9_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.l T5_9.l.l suffix8647 = some suffix8680 := by decide +kernel

private theorem ok_root_10_11_9_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.l T5_9.l.r suffix8680 = some suffix8704 := by decide +kernel

private theorem ok_root_10_11_9_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.r T5_9.l.l suffix8704 = some suffix8737 := by decide +kernel

private theorem ok_root_10_11_9_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.r.r T5_9.l.r suffix8737 = some suffix8758 := by decide +kernel

private theorem ok_root_10_11_9_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.l T5_9.l.l suffix8758 = some suffix8782 := by decide +kernel

private theorem ok_root_10_11_9_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.l T5_9.l.r suffix8782 = some suffix8783 := by decide +kernel

private theorem ok_root_10_11_9_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.r T5_9.l.l suffix8783 = some suffix8802 := by decide +kernel

private theorem ok_root_10_11_9_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.l T4_11.r.r T5_9.l.r suffix8802 = some suffix8803 := by decide +kernel

private theorem ok_root_10_11_9_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.l T5_9.l.l suffix8803 = some suffix8836 := by decide +kernel

private theorem ok_root_10_11_9_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.l T5_9.l.r suffix8836 = some suffix8859 := by decide +kernel

private theorem ok_root_10_11_9_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.r T5_9.l.l suffix8859 = some suffix8892 := by decide +kernel

private theorem ok_root_10_11_9_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.l.r T4_11.r.r T5_9.l.r suffix8892 = some suffix8914 := by decide +kernel

private theorem ok_root_10_11_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_5.r T3_10.l T4_11.r T5_9.l suffix8376 = some suffix8914 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_10.l T4_11.r T5_9.l suffix8377 = some suffix8914
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8611)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8402)
            · exact ok_root_10_11_9_b10_b0
            · exact ok_root_10_11_9_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8404)
            · exact ok_root_10_11_9_b10_b2
            · exact ok_root_10_11_9_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8438)
            · exact ok_root_10_11_9_b10_b4
            · exact ok_root_10_11_9_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8493)
            · exact ok_root_10_11_9_b10_b6
            · exact ok_root_10_11_9_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8528)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8526)
            · exact ok_root_10_11_9_b10_b8
            · exact ok_root_10_11_9_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8528)
            · exact ok_root_10_11_9_b10_b10
            · exact ok_root_10_11_9_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8561)
            · exact ok_root_10_11_9_b10_b12
            · exact ok_root_10_11_9_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8604)
            · exact ok_root_10_11_9_b10_b14
            · exact ok_root_10_11_9_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8758)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
            · exact ok_root_10_11_9_b10_b16
            · exact ok_root_10_11_9_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
            · exact ok_root_10_11_9_b10_b18
            · exact ok_root_10_11_9_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8680)
            · exact ok_root_10_11_9_b10_b20
            · exact ok_root_10_11_9_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8737)
            · exact ok_root_10_11_9_b10_b22
            · exact ok_root_10_11_9_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8782)
            · exact ok_root_10_11_9_b10_b24
            · exact ok_root_10_11_9_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8802)
            · exact ok_root_10_11_9_b10_b26
            · exact ok_root_10_11_9_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8836)
            · exact ok_root_10_11_9_b10_b28
            · exact ok_root_10_11_9_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8892)
            · exact ok_root_10_11_9_b10_b30
            · exact ok_root_10_11_9_b10_b31

private theorem ok_root_10_11_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_5.r T3_10.l T4_11.r T5_9.r suffix8914 = some suffix8921 := by decide +kernel

private theorem ok_root_10_11_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_7.l T2_5.r T3_10.r T4_11.l T5_9.l suffix8921 = some suffix9138 := by decide +kernel

private theorem ok_root_10_11_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_7.l T2_5.r T3_10.r T4_11.l T5_9.r suffix9138 = some suffix9139 := by decide +kernel

private theorem ok_root_10_11_9_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.l T5_9.l.l suffix9140 = some suffix9173 := by decide +kernel

private theorem ok_root_10_11_9_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.l T5_9.l.r suffix9173 = some suffix9206 := by decide +kernel

private theorem ok_root_10_11_9_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.r T5_9.l.l suffix9206 = some suffix9239 := by decide +kernel

private theorem ok_root_10_11_9_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.r.l T4_11.r.r T5_9.l.r suffix9239 = some suffix9263 := by decide +kernel

private theorem ok_root_10_11_9_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.l T5_9.l.l suffix9263 = some suffix9264 := by decide +kernel

private theorem ok_root_10_11_9_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.l T5_9.l.r suffix9264 = some suffix9265 := by decide +kernel

private theorem ok_root_10_11_9_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.r T5_9.l.l suffix9265 = some suffix9266 := by decide +kernel

private theorem ok_root_10_11_9_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.l T3_10.r.r T4_11.r.r T5_9.l.r suffix9266 = some suffix9267 := by decide +kernel

private theorem ok_root_10_11_9_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.l T5_9.l.l suffix9267 = some suffix9300 := by decide +kernel

private theorem ok_root_10_11_9_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.l T5_9.l.r suffix9300 = some suffix9332 := by decide +kernel

private theorem ok_root_10_11_9_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.r T5_9.l.l suffix9332 = some suffix9365 := by decide +kernel

private theorem ok_root_10_11_9_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.r.l T4_11.r.r T5_9.l.r suffix9365 = some suffix9391 := by decide +kernel

private theorem ok_root_10_11_9_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.l T5_9.l.l suffix9391 = some suffix9392 := by decide +kernel

private theorem ok_root_10_11_9_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.l T5_9.l.r suffix9392 = some suffix9393 := by decide +kernel

private theorem ok_root_10_11_9_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.r T5_9.l.l suffix9393 = some suffix9394 := by decide +kernel

private theorem ok_root_10_11_9_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_5.r.r T3_10.r.r T4_11.r.r T5_9.l.r suffix9394 = some suffix9395 := by decide +kernel

private theorem ok_root_10_11_9_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.l T5_9.l.l suffix9395 = some suffix9428 := by decide +kernel

private theorem ok_root_10_11_9_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.l T5_9.l.r suffix9428 = some suffix9460 := by decide +kernel

private theorem ok_root_10_11_9_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.r T5_9.l.l suffix9460 = some suffix9493 := by decide +kernel

private theorem ok_root_10_11_9_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.r.l T4_11.r.r T5_9.l.r suffix9493 = some suffix9526 := by decide +kernel

private theorem ok_root_10_11_9_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.r.l T5_9.l.l suffix9526 = some suffix9527 := by decide +kernel

private theorem ok_root_10_11_9_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.r.l T5_9.l.r suffix9527 = some suffix9528 := by decide +kernel

private theorem ok_root_10_11_9_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.r.r T5_9.l.l suffix9528 = some suffix9529 := by decide +kernel

private theorem ok_root_10_11_9_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.l T3_10.r.r T4_11.r.r T5_9.l.r suffix9529 = some suffix9530 := by decide +kernel

private theorem ok_root_10_11_9_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.r.l T4_11.r.l T5_9.l.l suffix9530 = some suffix9563 := by decide +kernel

private theorem ok_root_10_11_9_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.r.l T4_11.r.l T5_9.l.r suffix9563 = some suffix9596 := by decide +kernel

private theorem ok_root_10_11_9_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.r.l T4_11.r.r T5_9.l.l suffix9596 = some suffix9629 := by decide +kernel

private theorem ok_root_10_11_9_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.r.l T4_11.r.r T5_9.l.r suffix9629 = some suffix9662 := by decide +kernel

private theorem ok_root_10_11_9_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.r.r T4_11.r.l T5_9.l.l suffix9662 = some suffix9663 := by decide +kernel

private theorem ok_root_10_11_9_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.r.r T4_11.r.l T5_9.l.r suffix9663 = some suffix9664 := by decide +kernel

private theorem ok_root_10_11_9_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_5.r.r T3_10.r.r T4_11.r.r T5_9.l.l suffix9664 = some suffix9665 := by decide +kernel

private theorem ok_root_10_11_9_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_5.r.r T3_10.r.r T4_11.r.r T5_9.l.r suffix9665 = some suffix9666 := by decide +kernel

private theorem ok_root_10_11_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_7.l T2_5.r T3_10.r T4_11.r T5_9.l suffix9139 = some suffix9666 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.r T3_10.r T4_11.r T5_9.l suffix9140 = some suffix9666
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9395)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9267)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9173)
            · exact ok_root_10_11_9_b14_b0
            · exact ok_root_10_11_9_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9239)
            · exact ok_root_10_11_9_b14_b2
            · exact ok_root_10_11_9_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9264)
            · exact ok_root_10_11_9_b14_b4
            · exact ok_root_10_11_9_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
            · exact ok_root_10_11_9_b14_b6
            · exact ok_root_10_11_9_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9300)
            · exact ok_root_10_11_9_b14_b8
            · exact ok_root_10_11_9_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9365)
            · exact ok_root_10_11_9_b14_b10
            · exact ok_root_10_11_9_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9392)
            · exact ok_root_10_11_9_b14_b12
            · exact ok_root_10_11_9_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9394)
            · exact ok_root_10_11_9_b14_b14
            · exact ok_root_10_11_9_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9530)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9526)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9428)
            · exact ok_root_10_11_9_b14_b16
            · exact ok_root_10_11_9_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9493)
            · exact ok_root_10_11_9_b14_b18
            · exact ok_root_10_11_9_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9527)
            · exact ok_root_10_11_9_b14_b20
            · exact ok_root_10_11_9_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9529)
            · exact ok_root_10_11_9_b14_b22
            · exact ok_root_10_11_9_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9662)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9563)
            · exact ok_root_10_11_9_b14_b24
            · exact ok_root_10_11_9_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9629)
            · exact ok_root_10_11_9_b14_b26
            · exact ok_root_10_11_9_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9663)
            · exact ok_root_10_11_9_b14_b28
            · exact ok_root_10_11_9_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9665)
            · exact ok_root_10_11_9_b14_b30
            · exact ok_root_10_11_9_b14_b31

private theorem ok_root_10_11_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_7.l T2_5.r T3_10.r T4_11.r T5_9.r suffix9666 = some suffix9683 := by decide +kernel

private theorem ok_root_10_11_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_7.r T2_5.l T3_10.l T4_11.l T5_9.l suffix9683 = some suffix9684 := by decide +kernel

private theorem ok_root_10_11_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_7.r T2_5.l T3_10.l T4_11.l T5_9.r suffix9684 = some suffix9684 := by decide +kernel

private theorem ok_root_10_11_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_7.r T2_5.l T3_10.l T4_11.r T5_9.l suffix9684 = some suffix9690 := by decide +kernel

private theorem ok_root_10_11_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_7.r T2_5.l T3_10.l T4_11.r T5_9.r suffix9690 = some suffix9691 := by decide +kernel

private theorem ok_root_10_11_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_7.r T2_5.l T3_10.r T4_11.l T5_9.l suffix9691 = some suffix9692 := by decide +kernel

private theorem ok_root_10_11_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_7.r T2_5.l T3_10.r T4_11.l T5_9.r suffix9692 = some suffix9692 := by decide +kernel

private theorem ok_root_10_11_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_7.r T2_5.l T3_10.r T4_11.r T5_9.l suffix9692 = some suffix9701 := by decide +kernel

private theorem ok_root_10_11_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_7.r T2_5.l T3_10.r T4_11.r T5_9.r suffix9701 = some suffix9702 := by decide +kernel

private theorem ok_root_10_11_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_7.r T2_5.r T3_10.l T4_11.l T5_9.l suffix9702 = some suffix9709 := by decide +kernel

private theorem ok_root_10_11_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_7.r T2_5.r T3_10.l T4_11.l T5_9.r suffix9709 = some suffix9709 := by decide +kernel

private theorem ok_root_10_11_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_7.r T2_5.r T3_10.l T4_11.r T5_9.l suffix9709 = some suffix9844 := by decide +kernel

private theorem ok_root_10_11_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_7.r T2_5.r T3_10.l T4_11.r T5_9.r suffix9844 = some suffix9845 := by decide +kernel

private theorem ok_root_10_11_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_7.r T2_5.r T3_10.r T4_11.l T5_9.l suffix9845 = some suffix9846 := by decide +kernel

private theorem ok_root_10_11_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_7.r T2_5.r T3_10.r T4_11.l T5_9.r suffix9846 = some suffix9847 := by decide +kernel

private theorem ok_root_10_11_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_7.r T2_5.r T3_10.r T4_11.r T5_9.l suffix9847 = some suffix9968 := by decide +kernel

private theorem ok_root_10_11_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_7.r T2_5.r T3_10.r T4_11.r T5_9.r suffix9968 = some suffix9979 := by decide +kernel

private theorem ok_root_10_11_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_10.v).add T4_11.v).add T5_9.v) T1_7 T2_5 T3_10 T4_11 T5_9 suffix7747 = some suffix9979 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_5 T3_10 T4_11 T5_9 suffix7748 = some suffix9979
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9683)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8135)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7822)
            · exact ok_root_10_11_9_b0
            · exact ok_root_10_11_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7946)
            · exact ok_root_10_11_9_b2
            · exact ok_root_10_11_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
            · exact ok_root_10_11_9_b4
            · exact ok_root_10_11_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8128)
            · exact ok_root_10_11_9_b6
            · exact ok_root_10_11_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8921)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8375)
            · exact ok_root_10_11_9_b8
            · exact ok_root_10_11_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8914)
            · exact ok_root_10_11_9_b10
            · exact ok_root_10_11_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9138)
            · exact ok_root_10_11_9_b12
            · exact ok_root_10_11_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9666)
            · exact ok_root_10_11_9_b14
            · exact ok_root_10_11_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9702)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9684)
            · exact ok_root_10_11_9_b16
            · exact ok_root_10_11_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9690)
            · exact ok_root_10_11_9_b18
            · exact ok_root_10_11_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9692)
            · exact ok_root_10_11_9_b20
            · exact ok_root_10_11_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9701)
            · exact ok_root_10_11_9_b22
            · exact ok_root_10_11_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9709)
            · exact ok_root_10_11_9_b24
            · exact ok_root_10_11_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9844)
            · exact ok_root_10_11_9_b26
            · exact ok_root_10_11_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9847)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
            · exact ok_root_10_11_9_b28
            · exact ok_root_10_11_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9968)
            · exact ok_root_10_11_9_b30
            · exact ok_root_10_11_9_b31

private theorem ok_root_10_11_10 : run_root_10_11 T5_10 suffix9979 = some suffix9982 := by decide +kernel

private theorem ok_root_10_11_11 : run_root_10_11 T5_11 suffix9982 = some suffix9982 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix3019 = some suffix9982 := by
  have h12 : allH [] run_root_10_11 suffix9982 = some suffix9982 := rfl
  have h11 := prepend (f := run_root_10_11) ok_root_10_11_11 h12
  have h10 := prepend (f := run_root_10_11) ok_root_10_11_10 h11
  have h9 := prepend (f := run_root_10_11) ok_root_10_11_9 h10
  have h8 := prepend (f := run_root_10_11) ok_root_10_11_8 h9
  have h7 := prepend (f := run_root_10_11) ok_root_10_11_7 h8
  have h6 := prepend (f := run_root_10_11) ok_root_10_11_6 h7
  have h5 := prepend (f := run_root_10_11) ok_root_10_11_5 h6
  have h4 := prepend (f := run_root_10_11) ok_root_10_11_4 h5
  have h3 := prepend (f := run_root_10_11) ok_root_10_11_3 h4
  have h2 := prepend (f := run_root_10_11) ok_root_10_11_2 h3
  have h1 := prepend (f := run_root_10_11) ok_root_10_11_1 h2
  have h0 := prepend (f := run_root_10_11) ok_root_10_11_0 h1
  exact h0

private theorem ok_root_10 : run_root T3_10 suffix2663 = some suffix9982 := by
  have h12 : allH [] run_root_10 suffix9982 = some suffix9982 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

private theorem ok_root_11 : run_root T3_11 suffix9982 = some suffix10028 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_5.v) T1_7 T2_5 L3 L4 L5 suffix0 = some suffix10028 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_5 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_05

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_7_5 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_5 L3 L4 L5 hs_7_5 = true := by
  rw [Replay07_05.original]
  exact Replay07_05.checked
#print axioms sub2_7_5
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_7_5 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
