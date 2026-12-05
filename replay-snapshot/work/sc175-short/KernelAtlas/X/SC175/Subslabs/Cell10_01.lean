import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell10_01
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_1.v).add v.v) T1_10 T2_1 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix2 = some suffix9 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix9 = some suffix16 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix16 = some suffix42 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix42 = some suffix74 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix74 = some suffix90 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix90 = some suffix109 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix109 = some suffix252 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_1.v).add T3_8.v).add v.v) T1_10 T2_1 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix252 = some suffix252 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix252 = some suffix252 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix252 = some suffix254 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix254 = some suffix256 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix256 = some suffix256 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix256 = some suffix259 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix259 = some suffix286 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix286 = some suffix306 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix306 = some suffix370 := by decide +kernel

private noncomputable def run_root_8_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_8.v).add T4_9.v).add v.v) T1_10 T2_1 T3_8 T4_9 v

private theorem ok_root_8_9_0 : run_root_8_9 T5_0 suffix370 = some suffix370 := by decide +kernel

private theorem ok_root_8_9_1 : run_root_8_9 T5_1 suffix370 = some suffix370 := by decide +kernel

private theorem ok_root_8_9_2 : run_root_8_9 T5_2 suffix370 = some suffix370 := by decide +kernel

private theorem ok_root_8_9_3 : run_root_8_9 T5_3 suffix370 = some suffix371 := by decide +kernel

private theorem ok_root_8_9_4 : run_root_8_9 T5_4 suffix371 = some suffix372 := by decide +kernel

private theorem ok_root_8_9_5 : run_root_8_9 T5_5 suffix372 = some suffix443 := by decide +kernel

private theorem ok_root_8_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_1.l T3_8.l T4_9.l T5_6.l suffix444 = some suffix447 := by decide +kernel

private theorem ok_root_8_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_1.l T3_8.l T4_9.l T5_6.r suffix447 = some suffix448 := by decide +kernel

private theorem ok_root_8_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_1.l T3_8.l T4_9.r T5_6.l suffix448 = some suffix448 := by decide +kernel

private theorem ok_root_8_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_1.l T3_8.l T4_9.r T5_6.r suffix448 = some suffix448 := by decide +kernel

private theorem ok_root_8_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_1.l T3_8.r T4_9.l T5_6.l suffix448 = some suffix449 := by decide +kernel

private theorem ok_root_8_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_1.l T3_8.r T4_9.l T5_6.r suffix449 = some suffix449 := by decide +kernel

private theorem ok_root_8_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_1.l T3_8.r T4_9.r T5_6.l suffix449 = some suffix449 := by decide +kernel

private theorem ok_root_8_9_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_1.l T3_8.r T4_9.r T5_6.r suffix449 = some suffix449 := by decide +kernel

private theorem ok_root_8_9_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_1.r T3_8.l T4_9.l T5_6.l suffix449 = some suffix466 := by decide +kernel

private theorem ok_root_8_9_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_1.r T3_8.l T4_9.l T5_6.r suffix466 = some suffix471 := by decide +kernel

private theorem ok_root_8_9_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_1.r T3_8.l T4_9.r T5_6.l suffix471 = some suffix472 := by decide +kernel

private theorem ok_root_8_9_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_1.r T3_8.l T4_9.r T5_6.r suffix472 = some suffix473 := by decide +kernel

private theorem ok_root_8_9_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_1.r T3_8.r T4_9.l T5_6.l suffix473 = some suffix480 := by decide +kernel

private theorem ok_root_8_9_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_1.r T3_8.r T4_9.l T5_6.r suffix480 = some suffix481 := by decide +kernel

private theorem ok_root_8_9_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_1.r T3_8.r T4_9.r T5_6.l suffix481 = some suffix482 := by decide +kernel

private theorem ok_root_8_9_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_1.r T3_8.r T4_9.r T5_6.r suffix482 = some suffix483 := by decide +kernel

private theorem ok_root_8_9_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_1.l T3_8.l T4_9.l T5_6.l suffix483 = some suffix500 := by decide +kernel

private theorem ok_root_8_9_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_1.l T3_8.l T4_9.l T5_6.r suffix500 = some suffix501 := by decide +kernel

private theorem ok_root_8_9_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_1.l T3_8.l T4_9.r T5_6.l suffix501 = some suffix502 := by decide +kernel

private theorem ok_root_8_9_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_1.l T3_8.l T4_9.r T5_6.r suffix502 = some suffix503 := by decide +kernel

private theorem ok_root_8_9_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_1.l T3_8.r T4_9.l T5_6.l suffix503 = some suffix504 := by decide +kernel

private theorem ok_root_8_9_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_1.l T3_8.r T4_9.l T5_6.r suffix504 = some suffix505 := by decide +kernel

private theorem ok_root_8_9_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_1.l T3_8.r T4_9.r T5_6.l suffix505 = some suffix506 := by decide +kernel

private theorem ok_root_8_9_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_1.l T3_8.r T4_9.r T5_6.r suffix506 = some suffix507 := by decide +kernel

private theorem ok_root_8_9_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_1.r T3_8.l T4_9.l T5_6.l suffix507 = some suffix751 := by decide +kernel

private theorem ok_root_8_9_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_1.r T3_8.l T4_9.l T5_6.r suffix751 = some suffix848 := by decide +kernel

private theorem ok_root_8_9_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_1.r T3_8.l T4_9.r T5_6.l suffix848 = some suffix933 := by decide +kernel

private theorem ok_root_8_9_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_1.r T3_8.l T4_9.r T5_6.r suffix933 = some suffix969 := by decide +kernel

private theorem ok_root_8_9_6_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.l suffix970 = some suffix971 := by decide +kernel

private theorem ok_root_8_9_6_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.r suffix971 = some suffix972 := by decide +kernel

private theorem ok_root_8_9_6_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.l suffix972 = some suffix973 := by decide +kernel

private theorem ok_root_8_9_6_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.r suffix973 = some suffix974 := by decide +kernel

private theorem ok_root_8_9_6_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.l suffix974 = some suffix975 := by decide +kernel

private theorem ok_root_8_9_6_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.r suffix975 = some suffix976 := by decide +kernel

private theorem ok_root_8_9_6_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.l suffix976 = some suffix977 := by decide +kernel

private theorem ok_root_8_9_6_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.r suffix977 = some suffix978 := by decide +kernel

private theorem ok_root_8_9_6_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.l suffix978 = some suffix998 := by decide +kernel

private theorem ok_root_8_9_6_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.r suffix998 = some suffix1029 := by decide +kernel

private theorem ok_root_8_9_6_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.l suffix1029 = some suffix1051 := by decide +kernel

private theorem ok_root_8_9_6_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.r suffix1051 = some suffix1084 := by decide +kernel

private theorem ok_root_8_9_6_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.l suffix1084 = some suffix1085 := by decide +kernel

private theorem ok_root_8_9_6_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.r suffix1085 = some suffix1093 := by decide +kernel

private theorem ok_root_8_9_6_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.l suffix1093 = some suffix1094 := by decide +kernel

private theorem ok_root_8_9_6_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.r suffix1094 = some suffix1108 := by decide +kernel

private theorem ok_root_8_9_6_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.l suffix1108 = some suffix1121 := by decide +kernel

private theorem ok_root_8_9_6_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.r suffix1121 = some suffix1135 := by decide +kernel

private theorem ok_root_8_9_6_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.l suffix1135 = some suffix1164 := by decide +kernel

private theorem ok_root_8_9_6_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.r suffix1164 = some suffix1194 := by decide +kernel

private theorem ok_root_8_9_6_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.l suffix1194 = some suffix1195 := by decide +kernel

private theorem ok_root_8_9_6_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.r suffix1195 = some suffix1196 := by decide +kernel

private theorem ok_root_8_9_6_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.l suffix1196 = some suffix1203 := by decide +kernel

private theorem ok_root_8_9_6_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.r suffix1203 = some suffix1216 := by decide +kernel

private theorem ok_root_8_9_6_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.l suffix1216 = some suffix1245 := by decide +kernel

private theorem ok_root_8_9_6_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.r suffix1245 = some suffix1278 := by decide +kernel

private theorem ok_root_8_9_6_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.l suffix1278 = some suffix1311 := by decide +kernel

private theorem ok_root_8_9_6_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.r suffix1311 = some suffix1344 := by decide +kernel

private theorem ok_root_8_9_6_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.l suffix1344 = some suffix1351 := by decide +kernel

private theorem ok_root_8_9_6_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.r suffix1351 = some suffix1375 := by decide +kernel

private theorem ok_root_8_9_6_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.l suffix1375 = some suffix1400 := by decide +kernel

private theorem ok_root_8_9_6_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.r suffix1400 = some suffix1433 := by decide +kernel

private theorem ok_root_8_9_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_1.r T3_8.r T4_9.l T5_6.l suffix969 = some suffix1433 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_8.r T4_9.l T5_6.l suffix970 = some suffix1433
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix978)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
            · exact ok_root_8_9_6_b28_b0
            · exact ok_root_8_9_6_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix973)
            · exact ok_root_8_9_6_b28_b2
            · exact ok_root_8_9_6_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix975)
            · exact ok_root_8_9_6_b28_b4
            · exact ok_root_8_9_6_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix977)
            · exact ok_root_8_9_6_b28_b6
            · exact ok_root_8_9_6_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
            · exact ok_root_8_9_6_b28_b8
            · exact ok_root_8_9_6_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_8_9_6_b28_b10
            · exact ok_root_8_9_6_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
            · exact ok_root_8_9_6_b28_b12
            · exact ok_root_8_9_6_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_8_9_6_b28_b14
            · exact ok_root_8_9_6_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1216)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1121)
            · exact ok_root_8_9_6_b28_b16
            · exact ok_root_8_9_6_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1164)
            · exact ok_root_8_9_6_b28_b18
            · exact ok_root_8_9_6_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1195)
            · exact ok_root_8_9_6_b28_b20
            · exact ok_root_8_9_6_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1203)
            · exact ok_root_8_9_6_b28_b22
            · exact ok_root_8_9_6_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1245)
            · exact ok_root_8_9_6_b28_b24
            · exact ok_root_8_9_6_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
            · exact ok_root_8_9_6_b28_b26
            · exact ok_root_8_9_6_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
            · exact ok_root_8_9_6_b28_b28
            · exact ok_root_8_9_6_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
            · exact ok_root_8_9_6_b28_b30
            · exact ok_root_8_9_6_b28_b31

private theorem ok_root_8_9_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_1.r T3_8.r T4_9.l T5_6.r suffix1433 = some suffix1586 := by decide +kernel

private theorem ok_root_8_9_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_1.r T3_8.r T4_9.r T5_6.l suffix1586 = some suffix1714 := by decide +kernel

private theorem ok_root_8_9_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_1.r T3_8.r T4_9.r T5_6.r suffix1714 = some suffix1795 := by decide +kernel

private theorem ok_root_8_9_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_8.v).add T4_9.v).add T5_6.v) T1_10 T2_1 T3_8 T4_9 T5_6 suffix443 = some suffix1795 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_1 T3_8 T4_9 T5_6 suffix444 = some suffix1795
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix483)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix449)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix447)
            · exact ok_root_8_9_6_b0
            · exact ok_root_8_9_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix448)
            · exact ok_root_8_9_6_b2
            · exact ok_root_8_9_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix449)
            · exact ok_root_8_9_6_b4
            · exact ok_root_8_9_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix449)
            · exact ok_root_8_9_6_b6
            · exact ok_root_8_9_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix466)
            · exact ok_root_8_9_6_b8
            · exact ok_root_8_9_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix472)
            · exact ok_root_8_9_6_b10
            · exact ok_root_8_9_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix481)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix480)
            · exact ok_root_8_9_6_b12
            · exact ok_root_8_9_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix482)
            · exact ok_root_8_9_6_b14
            · exact ok_root_8_9_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix507)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
            · exact ok_root_8_9_6_b16
            · exact ok_root_8_9_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix502)
            · exact ok_root_8_9_6_b18
            · exact ok_root_8_9_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix504)
            · exact ok_root_8_9_6_b20
            · exact ok_root_8_9_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix506)
            · exact ok_root_8_9_6_b22
            · exact ok_root_8_9_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix751)
            · exact ok_root_8_9_6_b24
            · exact ok_root_8_9_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix933)
            · exact ok_root_8_9_6_b26
            · exact ok_root_8_9_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1433)
            · exact ok_root_8_9_6_b28
            · exact ok_root_8_9_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
            · exact ok_root_8_9_6_b30
            · exact ok_root_8_9_6_b31

private theorem ok_root_8_9_7 : run_root_8_9 T5_7 suffix1795 = some suffix1799 := by decide +kernel

private theorem ok_root_8_9_8 : run_root_8_9 T5_8 suffix1799 = some suffix1799 := by decide +kernel

private theorem ok_root_8_9_9 : run_root_8_9 T5_9 suffix1799 = some suffix1799 := by decide +kernel

private theorem ok_root_8_9_10 : run_root_8_9 T5_10 suffix1799 = some suffix1799 := by decide +kernel

private theorem ok_root_8_9_11 : run_root_8_9 T5_11 suffix1799 = some suffix1799 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix370 = some suffix1799 := by
  have h12 : allH [] run_root_8_9 suffix1799 = some suffix1799 := rfl
  have h11 := prepend (f := run_root_8_9) ok_root_8_9_11 h12
  have h10 := prepend (f := run_root_8_9) ok_root_8_9_10 h11
  have h9 := prepend (f := run_root_8_9) ok_root_8_9_9 h10
  have h8 := prepend (f := run_root_8_9) ok_root_8_9_8 h9
  have h7 := prepend (f := run_root_8_9) ok_root_8_9_7 h8
  have h6 := prepend (f := run_root_8_9) ok_root_8_9_6 h7
  have h5 := prepend (f := run_root_8_9) ok_root_8_9_5 h6
  have h4 := prepend (f := run_root_8_9) ok_root_8_9_4 h5
  have h3 := prepend (f := run_root_8_9) ok_root_8_9_3 h4
  have h2 := prepend (f := run_root_8_9) ok_root_8_9_2 h3
  have h1 := prepend (f := run_root_8_9) ok_root_8_9_1 h2
  have h0 := prepend (f := run_root_8_9) ok_root_8_9_0 h1
  exact h0

private theorem ok_root_8_10 : run_root_8 T4_10 suffix1799 = some suffix1804 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix1804 = some suffix1804 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix252 = some suffix1804 := by
  have h12 : allH [] run_root_8 suffix1804 = some suffix1804 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_1.v).add T3_9.v).add v.v) T1_10 T2_1 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix1804 = some suffix1804 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix1804 = some suffix1808 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix1808 = some suffix1940 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix1940 = some suffix2085 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix2085 = some suffix2087 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix2087 = some suffix2087 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix2087 = some suffix2089 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix2089 = some suffix2091 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix2091 = some suffix2094 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix2094 = some suffix2177 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix2177 = some suffix2179 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix2179 = some suffix2179 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix1804 = some suffix2179 := by
  have h12 : allH [] run_root_9 suffix2179 = some suffix2179 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_1.v).add T3_10.v).add v.v) T1_10 T2_1 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix2179 = some suffix2181 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix2181 = some suffix2185 := by decide +kernel

private noncomputable def run_root_10_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_10.v).add T4_2.v).add v.v) T1_10 T2_1 T3_10 T4_2 v

private theorem ok_root_10_2_0 : run_root_10_2 T5_0 suffix2185 = some suffix2185 := by decide +kernel

private theorem ok_root_10_2_1 : run_root_10_2 T5_1 suffix2185 = some suffix2185 := by decide +kernel

private theorem ok_root_10_2_2 : run_root_10_2 T5_2 suffix2185 = some suffix2185 := by decide +kernel

private theorem ok_root_10_2_3 : run_root_10_2 T5_3 suffix2185 = some suffix2237 := by decide +kernel

private theorem ok_root_10_2_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.l T4_2.l T5_4.l suffix2238 = some suffix2254 := by decide +kernel

private theorem ok_root_10_2_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.l T4_2.l T5_4.r suffix2254 = some suffix2259 := by decide +kernel

private theorem ok_root_10_2_4_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.l suffix2260 = some suffix2261 := by decide +kernel

private theorem ok_root_10_2_4_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.r suffix2261 = some suffix2262 := by decide +kernel

private theorem ok_root_10_2_4_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.l suffix2262 = some suffix2263 := by decide +kernel

private theorem ok_root_10_2_4_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.r suffix2263 = some suffix2264 := by decide +kernel

private theorem ok_root_10_2_4_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.l suffix2264 = some suffix2265 := by decide +kernel

private theorem ok_root_10_2_4_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.r suffix2265 = some suffix2266 := by decide +kernel

private theorem ok_root_10_2_4_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.l suffix2266 = some suffix2267 := by decide +kernel

private theorem ok_root_10_2_4_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.r suffix2267 = some suffix2268 := by decide +kernel

private theorem ok_root_10_2_4_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.l suffix2268 = some suffix2269 := by decide +kernel

private theorem ok_root_10_2_4_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.r suffix2269 = some suffix2274 := by decide +kernel

private theorem ok_root_10_2_4_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.l suffix2274 = some suffix2275 := by decide +kernel

private theorem ok_root_10_2_4_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.r suffix2275 = some suffix2276 := by decide +kernel

private theorem ok_root_10_2_4_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.l suffix2276 = some suffix2277 := by decide +kernel

private theorem ok_root_10_2_4_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.r suffix2277 = some suffix2278 := by decide +kernel

private theorem ok_root_10_2_4_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.l suffix2278 = some suffix2279 := by decide +kernel

private theorem ok_root_10_2_4_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.r suffix2279 = some suffix2280 := by decide +kernel

private theorem ok_root_10_2_4_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.l suffix2280 = some suffix2281 := by decide +kernel

private theorem ok_root_10_2_4_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.r suffix2281 = some suffix2312 := by decide +kernel

private theorem ok_root_10_2_4_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.l suffix2312 = some suffix2313 := by decide +kernel

private theorem ok_root_10_2_4_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.r suffix2313 = some suffix2346 := by decide +kernel

private theorem ok_root_10_2_4_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.l suffix2346 = some suffix2347 := by decide +kernel

private theorem ok_root_10_2_4_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.r suffix2347 = some suffix2348 := by decide +kernel

private theorem ok_root_10_2_4_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.l suffix2348 = some suffix2349 := by decide +kernel

private theorem ok_root_10_2_4_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.r suffix2349 = some suffix2374 := by decide +kernel

private theorem ok_root_10_2_4_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.l suffix2374 = some suffix2375 := by decide +kernel

private theorem ok_root_10_2_4_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.r suffix2375 = some suffix2404 := by decide +kernel

private theorem ok_root_10_2_4_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.l suffix2404 = some suffix2437 := by decide +kernel

private theorem ok_root_10_2_4_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.r suffix2437 = some suffix2470 := by decide +kernel

private theorem ok_root_10_2_4_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.l suffix2470 = some suffix2471 := by decide +kernel

private theorem ok_root_10_2_4_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.r suffix2471 = some suffix2495 := by decide +kernel

private theorem ok_root_10_2_4_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.l suffix2495 = some suffix2523 := by decide +kernel

private theorem ok_root_10_2_4_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.r suffix2523 = some suffix2556 := by decide +kernel

private theorem ok_root_10_2_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.l T4_2.r T5_4.l suffix2259 = some suffix2556 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_1.l T3_10.l T4_2.r T5_4.l suffix2260 = some suffix2556
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2280)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2261)
            · exact ok_root_10_2_4_b2_b0
            · exact ok_root_10_2_4_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2263)
            · exact ok_root_10_2_4_b2_b2
            · exact ok_root_10_2_4_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
            · exact ok_root_10_2_4_b2_b4
            · exact ok_root_10_2_4_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2267)
            · exact ok_root_10_2_4_b2_b6
            · exact ok_root_10_2_4_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2269)
            · exact ok_root_10_2_4_b2_b8
            · exact ok_root_10_2_4_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2275)
            · exact ok_root_10_2_4_b2_b10
            · exact ok_root_10_2_4_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
            · exact ok_root_10_2_4_b2_b12
            · exact ok_root_10_2_4_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2279)
            · exact ok_root_10_2_4_b2_b14
            · exact ok_root_10_2_4_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2374)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
            · exact ok_root_10_2_4_b2_b16
            · exact ok_root_10_2_4_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
            · exact ok_root_10_2_4_b2_b18
            · exact ok_root_10_2_4_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
            · exact ok_root_10_2_4_b2_b20
            · exact ok_root_10_2_4_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2349)
            · exact ok_root_10_2_4_b2_b22
            · exact ok_root_10_2_4_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
            · exact ok_root_10_2_4_b2_b24
            · exact ok_root_10_2_4_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2437)
            · exact ok_root_10_2_4_b2_b26
            · exact ok_root_10_2_4_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2471)
            · exact ok_root_10_2_4_b2_b28
            · exact ok_root_10_2_4_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2523)
            · exact ok_root_10_2_4_b2_b30
            · exact ok_root_10_2_4_b2_b31

private theorem ok_root_10_2_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.l T4_2.r T5_4.r suffix2556 = some suffix2709 := by decide +kernel

private theorem ok_root_10_2_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.r T4_2.l T5_4.l suffix2709 = some suffix2710 := by decide +kernel

private theorem ok_root_10_2_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.r T4_2.l T5_4.r suffix2710 = some suffix2711 := by decide +kernel

private theorem ok_root_10_2_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.r T4_2.r T5_4.l suffix2711 = some suffix2720 := by decide +kernel

private theorem ok_root_10_2_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.r T4_2.r T5_4.r suffix2720 = some suffix2727 := by decide +kernel

private theorem ok_root_10_2_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.l T4_2.l T5_4.l suffix2727 = some suffix2728 := by decide +kernel

private theorem ok_root_10_2_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.l T4_2.l T5_4.r suffix2728 = some suffix2729 := by decide +kernel

private theorem ok_root_10_2_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.l T4_2.r T5_4.l suffix2729 = some suffix2910 := by decide +kernel

private theorem ok_root_10_2_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.l T4_2.r T5_4.r suffix2910 = some suffix2957 := by decide +kernel

private theorem ok_root_10_2_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.r T4_2.l T5_4.l suffix2957 = some suffix2958 := by decide +kernel

private theorem ok_root_10_2_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.r T4_2.l T5_4.r suffix2958 = some suffix2958 := by decide +kernel

private theorem ok_root_10_2_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.r T4_2.r T5_4.l suffix2958 = some suffix2965 := by decide +kernel

private theorem ok_root_10_2_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.r T4_2.r T5_4.r suffix2965 = some suffix2977 := by decide +kernel

private theorem ok_root_10_2_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.l T4_2.l T5_4.l suffix2977 = some suffix2984 := by decide +kernel

private theorem ok_root_10_2_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_1.l T3_10.l T4_2.l T5_4.r suffix2984 = some suffix2985 := by decide +kernel

private theorem ok_root_10_2_4_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.l suffix2986 = some suffix2987 := by decide +kernel

private theorem ok_root_10_2_4_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.r suffix2987 = some suffix2988 := by decide +kernel

private theorem ok_root_10_2_4_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.l suffix2988 = some suffix2989 := by decide +kernel

private theorem ok_root_10_2_4_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.r suffix2989 = some suffix3022 := by decide +kernel

private theorem ok_root_10_2_4_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.l suffix3022 = some suffix3023 := by decide +kernel

private theorem ok_root_10_2_4_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.r suffix3023 = some suffix3036 := by decide +kernel

private theorem ok_root_10_2_4_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.l suffix3036 = some suffix3037 := by decide +kernel

private theorem ok_root_10_2_4_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.r suffix3037 = some suffix3069 := by decide +kernel

private theorem ok_root_10_2_4_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.l suffix3069 = some suffix3070 := by decide +kernel

private theorem ok_root_10_2_4_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.r suffix3070 = some suffix3071 := by decide +kernel

private theorem ok_root_10_2_4_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.l suffix3071 = some suffix3104 := by decide +kernel

private theorem ok_root_10_2_4_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.r suffix3104 = some suffix3137 := by decide +kernel

private theorem ok_root_10_2_4_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.l suffix3137 = some suffix3140 := by decide +kernel

private theorem ok_root_10_2_4_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.r suffix3140 = some suffix3160 := by decide +kernel

private theorem ok_root_10_2_4_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.l suffix3160 = some suffix3183 := by decide +kernel

private theorem ok_root_10_2_4_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.r suffix3183 = some suffix3216 := by decide +kernel

private theorem ok_root_10_2_4_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.l suffix3216 = some suffix3217 := by decide +kernel

private theorem ok_root_10_2_4_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.r suffix3217 = some suffix3218 := by decide +kernel

private theorem ok_root_10_2_4_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.l suffix3218 = some suffix3219 := by decide +kernel

private theorem ok_root_10_2_4_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.r suffix3219 = some suffix3220 := by decide +kernel

private theorem ok_root_10_2_4_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.l suffix3220 = some suffix3220 := by decide +kernel

private theorem ok_root_10_2_4_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.r suffix3220 = some suffix3221 := by decide +kernel

private theorem ok_root_10_2_4_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.l suffix3221 = some suffix3222 := by decide +kernel

private theorem ok_root_10_2_4_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.r suffix3222 = some suffix3238 := by decide +kernel

private theorem ok_root_10_2_4_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.l suffix3238 = some suffix3239 := by decide +kernel

private theorem ok_root_10_2_4_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.r suffix3239 = some suffix3240 := by decide +kernel

private theorem ok_root_10_2_4_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.l suffix3240 = some suffix3241 := by decide +kernel

private theorem ok_root_10_2_4_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.r suffix3241 = some suffix3242 := by decide +kernel

private theorem ok_root_10_2_4_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.l suffix3242 = some suffix3242 := by decide +kernel

private theorem ok_root_10_2_4_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.r suffix3242 = some suffix3243 := by decide +kernel

private theorem ok_root_10_2_4_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.l suffix3243 = some suffix3244 := by decide +kernel

private theorem ok_root_10_2_4_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.r suffix3244 = some suffix3271 := by decide +kernel

private theorem ok_root_10_2_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.l T4_2.r T5_4.l suffix2985 = some suffix3271 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.l T3_10.l T4_2.r T5_4.l suffix2986 = some suffix3271
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3069)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2987)
            · exact ok_root_10_2_4_b18_b0
            · exact ok_root_10_2_4_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2989)
            · exact ok_root_10_2_4_b18_b2
            · exact ok_root_10_2_4_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3023)
            · exact ok_root_10_2_4_b18_b4
            · exact ok_root_10_2_4_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3037)
            · exact ok_root_10_2_4_b18_b6
            · exact ok_root_10_2_4_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3070)
            · exact ok_root_10_2_4_b18_b8
            · exact ok_root_10_2_4_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
            · exact ok_root_10_2_4_b18_b10
            · exact ok_root_10_2_4_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3140)
            · exact ok_root_10_2_4_b18_b12
            · exact ok_root_10_2_4_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
            · exact ok_root_10_2_4_b18_b14
            · exact ok_root_10_2_4_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3238)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
            · exact ok_root_10_2_4_b18_b16
            · exact ok_root_10_2_4_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3219)
            · exact ok_root_10_2_4_b18_b18
            · exact ok_root_10_2_4_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
            · exact ok_root_10_2_4_b18_b20
            · exact ok_root_10_2_4_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3222)
            · exact ok_root_10_2_4_b18_b22
            · exact ok_root_10_2_4_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3242)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
            · exact ok_root_10_2_4_b18_b24
            · exact ok_root_10_2_4_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3241)
            · exact ok_root_10_2_4_b18_b26
            · exact ok_root_10_2_4_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3242)
            · exact ok_root_10_2_4_b18_b28
            · exact ok_root_10_2_4_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
            · exact ok_root_10_2_4_b18_b30
            · exact ok_root_10_2_4_b18_b31

private theorem ok_root_10_2_4_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.r.l suffix3272 = some suffix3273 := by decide +kernel

private theorem ok_root_10_2_4_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.r.r suffix3273 = some suffix3274 := by decide +kernel

private theorem ok_root_10_2_4_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.r.l suffix3274 = some suffix3307 := by decide +kernel

private theorem ok_root_10_2_4_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.r.r suffix3307 = some suffix3317 := by decide +kernel

private theorem ok_root_10_2_4_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.r.l suffix3317 = some suffix3318 := by decide +kernel

private theorem ok_root_10_2_4_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.r.r suffix3318 = some suffix3319 := by decide +kernel

private theorem ok_root_10_2_4_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.r.l suffix3319 = some suffix3352 := by decide +kernel

private theorem ok_root_10_2_4_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.r.r suffix3352 = some suffix3371 := by decide +kernel

private theorem ok_root_10_2_4_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.r.l suffix3371 = some suffix3372 := by decide +kernel

private theorem ok_root_10_2_4_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.r.r suffix3372 = some suffix3373 := by decide +kernel

private theorem ok_root_10_2_4_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.r.l suffix3373 = some suffix3406 := by decide +kernel

private theorem ok_root_10_2_4_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.r.r suffix3406 = some suffix3421 := by decide +kernel

private theorem ok_root_10_2_4_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.r.l suffix3421 = some suffix3422 := by decide +kernel

private theorem ok_root_10_2_4_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.r.r suffix3422 = some suffix3423 := by decide +kernel

private theorem ok_root_10_2_4_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.r.l suffix3423 = some suffix3456 := by decide +kernel

private theorem ok_root_10_2_4_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.r.r suffix3456 = some suffix3485 := by decide +kernel

private theorem ok_root_10_2_4_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.r.l suffix3485 = some suffix3486 := by decide +kernel

private theorem ok_root_10_2_4_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.r.r suffix3486 = some suffix3486 := by decide +kernel

private theorem ok_root_10_2_4_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.r.l suffix3486 = some suffix3487 := by decide +kernel

private theorem ok_root_10_2_4_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.r.r suffix3487 = some suffix3488 := by decide +kernel

private theorem ok_root_10_2_4_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.r.l suffix3488 = some suffix3489 := by decide +kernel

private theorem ok_root_10_2_4_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.r.r suffix3489 = some suffix3490 := by decide +kernel

private theorem ok_root_10_2_4_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.r.l suffix3490 = some suffix3512 := by decide +kernel

private theorem ok_root_10_2_4_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.r.r suffix3512 = some suffix3513 := by decide +kernel

private theorem ok_root_10_2_4_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.r.l suffix3513 = some suffix3514 := by decide +kernel

private theorem ok_root_10_2_4_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.r.r suffix3514 = some suffix3515 := by decide +kernel

private theorem ok_root_10_2_4_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.r.l suffix3515 = some suffix3516 := by decide +kernel

private theorem ok_root_10_2_4_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.r.r suffix3516 = some suffix3517 := by decide +kernel

private theorem ok_root_10_2_4_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.r.l suffix3517 = some suffix3518 := by decide +kernel

private theorem ok_root_10_2_4_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.r.r suffix3518 = some suffix3519 := by decide +kernel

private theorem ok_root_10_2_4_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.r.l suffix3519 = some suffix3552 := by decide +kernel

private theorem ok_root_10_2_4_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.r.r suffix3552 = some suffix3581 := by decide +kernel

private theorem ok_root_10_2_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_1.l T3_10.l T4_2.r T5_4.r suffix3271 = some suffix3581 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.l T3_10.l T4_2.r T5_4.r suffix3272 = some suffix3581
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3485)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3371)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3317)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
            · exact ok_root_10_2_4_b19_b0
            · exact ok_root_10_2_4_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3307)
            · exact ok_root_10_2_4_b19_b2
            · exact ok_root_10_2_4_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3318)
            · exact ok_root_10_2_4_b19_b4
            · exact ok_root_10_2_4_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3352)
            · exact ok_root_10_2_4_b19_b6
            · exact ok_root_10_2_4_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3372)
            · exact ok_root_10_2_4_b19_b8
            · exact ok_root_10_2_4_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3406)
            · exact ok_root_10_2_4_b19_b10
            · exact ok_root_10_2_4_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3422)
            · exact ok_root_10_2_4_b19_b12
            · exact ok_root_10_2_4_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3456)
            · exact ok_root_10_2_4_b19_b14
            · exact ok_root_10_2_4_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3513)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3488)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
            · exact ok_root_10_2_4_b19_b16
            · exact ok_root_10_2_4_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3487)
            · exact ok_root_10_2_4_b19_b18
            · exact ok_root_10_2_4_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3489)
            · exact ok_root_10_2_4_b19_b20
            · exact ok_root_10_2_4_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3512)
            · exact ok_root_10_2_4_b19_b22
            · exact ok_root_10_2_4_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3517)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3514)
            · exact ok_root_10_2_4_b19_b24
            · exact ok_root_10_2_4_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3516)
            · exact ok_root_10_2_4_b19_b26
            · exact ok_root_10_2_4_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3518)
            · exact ok_root_10_2_4_b19_b28
            · exact ok_root_10_2_4_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
            · exact ok_root_10_2_4_b19_b30
            · exact ok_root_10_2_4_b19_b31

private theorem ok_root_10_2_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.r T4_2.l T5_4.l suffix3581 = some suffix3582 := by decide +kernel

private theorem ok_root_10_2_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_1.l T3_10.r T4_2.l T5_4.r suffix3582 = some suffix3583 := by decide +kernel

private theorem ok_root_10_2_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.r T4_2.r T5_4.l suffix3583 = some suffix3615 := by decide +kernel

private theorem ok_root_10_2_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_1.l T3_10.r T4_2.r T5_4.r suffix3615 = some suffix3700 := by decide +kernel

private theorem ok_root_10_2_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.l T4_2.l T5_4.l suffix3700 = some suffix3701 := by decide +kernel

private theorem ok_root_10_2_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.l T4_2.l T5_4.r suffix3701 = some suffix3702 := by decide +kernel

private theorem ok_root_10_2_4_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_2.r.l T5_4.l.l suffix3703 = some suffix3704 := by decide +kernel

private theorem ok_root_10_2_4_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_2.r.l T5_4.l.r suffix3704 = some suffix3705 := by decide +kernel

private theorem ok_root_10_2_4_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_2.r.r T5_4.l.l suffix3705 = some suffix3737 := by decide +kernel

private theorem ok_root_10_2_4_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_2.r.r T5_4.l.r suffix3737 = some suffix3770 := by decide +kernel

private theorem ok_root_10_2_4_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_2.r.l T5_4.l.l suffix3770 = some suffix3771 := by decide +kernel

private theorem ok_root_10_2_4_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_2.r.l T5_4.l.r suffix3771 = some suffix3787 := by decide +kernel

private theorem ok_root_10_2_4_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_2.r.r T5_4.l.l suffix3787 = some suffix3817 := by decide +kernel

private theorem ok_root_10_2_4_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_2.r.r T5_4.l.r suffix3817 = some suffix3850 := by decide +kernel

private theorem ok_root_10_2_4_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_2.r.l T5_4.l.l suffix3850 = some suffix3851 := by decide +kernel

private theorem ok_root_10_2_4_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_2.r.l T5_4.l.r suffix3851 = some suffix3852 := by decide +kernel

private theorem ok_root_10_2_4_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_2.r.r T5_4.l.l suffix3852 = some suffix3865 := by decide +kernel

private theorem ok_root_10_2_4_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_2.r.r T5_4.l.r suffix3865 = some suffix3889 := by decide +kernel

private theorem ok_root_10_2_4_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_2.r.l T5_4.l.l suffix3889 = some suffix3890 := by decide +kernel

private theorem ok_root_10_2_4_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_2.r.l T5_4.l.r suffix3890 = some suffix3891 := by decide +kernel

private theorem ok_root_10_2_4_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_2.r.r T5_4.l.l suffix3891 = some suffix3907 := by decide +kernel

private theorem ok_root_10_2_4_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_2.r.r T5_4.l.r suffix3907 = some suffix3932 := by decide +kernel

private theorem ok_root_10_2_4_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_2.r.l T5_4.l.l suffix3932 = some suffix3933 := by decide +kernel

private theorem ok_root_10_2_4_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_2.r.l T5_4.l.r suffix3933 = some suffix3934 := by decide +kernel

private theorem ok_root_10_2_4_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_2.r.r T5_4.l.l suffix3934 = some suffix3935 := by decide +kernel

private theorem ok_root_10_2_4_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_2.r.r T5_4.l.r suffix3935 = some suffix3936 := by decide +kernel

private theorem ok_root_10_2_4_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_2.r.l T5_4.l.l suffix3936 = some suffix3936 := by decide +kernel

private theorem ok_root_10_2_4_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_2.r.l T5_4.l.r suffix3936 = some suffix3937 := by decide +kernel

private theorem ok_root_10_2_4_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_2.r.r T5_4.l.l suffix3937 = some suffix3948 := by decide +kernel

private theorem ok_root_10_2_4_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_2.r.r T5_4.l.r suffix3948 = some suffix3979 := by decide +kernel

private theorem ok_root_10_2_4_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_2.r.l T5_4.l.l suffix3979 = some suffix3979 := by decide +kernel

private theorem ok_root_10_2_4_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_2.r.l T5_4.l.r suffix3979 = some suffix3979 := by decide +kernel

private theorem ok_root_10_2_4_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_2.r.r T5_4.l.l suffix3979 = some suffix3980 := by decide +kernel

private theorem ok_root_10_2_4_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_2.r.r T5_4.l.r suffix3980 = some suffix3981 := by decide +kernel

private theorem ok_root_10_2_4_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_2.r.l T5_4.l.l suffix3981 = some suffix3981 := by decide +kernel

private theorem ok_root_10_2_4_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_2.r.l T5_4.l.r suffix3981 = some suffix3981 := by decide +kernel

private theorem ok_root_10_2_4_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_2.r.r T5_4.l.l suffix3981 = some suffix3986 := by decide +kernel

private theorem ok_root_10_2_4_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_2.r.r T5_4.l.r suffix3986 = some suffix4006 := by decide +kernel

private theorem ok_root_10_2_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.l T4_2.r T5_4.l suffix3702 = some suffix4006 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_10.l T4_2.r T5_4.l suffix3703 = some suffix4006
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3932)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3850)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3704)
            · exact ok_root_10_2_4_b26_b0
            · exact ok_root_10_2_4_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3737)
            · exact ok_root_10_2_4_b26_b2
            · exact ok_root_10_2_4_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3771)
            · exact ok_root_10_2_4_b26_b4
            · exact ok_root_10_2_4_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3817)
            · exact ok_root_10_2_4_b26_b6
            · exact ok_root_10_2_4_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3851)
            · exact ok_root_10_2_4_b26_b8
            · exact ok_root_10_2_4_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3865)
            · exact ok_root_10_2_4_b26_b10
            · exact ok_root_10_2_4_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3890)
            · exact ok_root_10_2_4_b26_b12
            · exact ok_root_10_2_4_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3907)
            · exact ok_root_10_2_4_b26_b14
            · exact ok_root_10_2_4_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3979)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3933)
            · exact ok_root_10_2_4_b26_b16
            · exact ok_root_10_2_4_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3935)
            · exact ok_root_10_2_4_b26_b18
            · exact ok_root_10_2_4_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3936)
            · exact ok_root_10_2_4_b26_b20
            · exact ok_root_10_2_4_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3948)
            · exact ok_root_10_2_4_b26_b22
            · exact ok_root_10_2_4_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3981)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3979)
            · exact ok_root_10_2_4_b26_b24
            · exact ok_root_10_2_4_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3980)
            · exact ok_root_10_2_4_b26_b26
            · exact ok_root_10_2_4_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3981)
            · exact ok_root_10_2_4_b26_b28
            · exact ok_root_10_2_4_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3986)
            · exact ok_root_10_2_4_b26_b30
            · exact ok_root_10_2_4_b26_b31

private theorem ok_root_10_2_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.l T4_2.r T5_4.r suffix4006 = some suffix4243 := by decide +kernel

private theorem ok_root_10_2_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.r T4_2.l T5_4.l suffix4243 = some suffix4243 := by decide +kernel

private theorem ok_root_10_2_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.r T4_2.l T5_4.r suffix4243 = some suffix4244 := by decide +kernel

private theorem ok_root_10_2_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.r T4_2.r T5_4.l suffix4244 = some suffix4305 := by decide +kernel

private theorem ok_root_10_2_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.r T4_2.r T5_4.r suffix4305 = some suffix4418 := by decide +kernel

private theorem ok_root_10_2_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_10.v).add T4_2.v).add T5_4.v) T1_10 T2_1 T3_10 T4_2 T5_4 suffix2237 = some suffix4418 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_1 T3_10 T4_2 T5_4 suffix2238 = some suffix4418
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2977)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2727)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
            · exact ok_root_10_2_4_b0
            · exact ok_root_10_2_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
            · exact ok_root_10_2_4_b2
            · exact ok_root_10_2_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2710)
            · exact ok_root_10_2_4_b4
            · exact ok_root_10_2_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2720)
            · exact ok_root_10_2_4_b6
            · exact ok_root_10_2_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2728)
            · exact ok_root_10_2_4_b8
            · exact ok_root_10_2_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2910)
            · exact ok_root_10_2_4_b10
            · exact ok_root_10_2_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
            · exact ok_root_10_2_4_b12
            · exact ok_root_10_2_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2965)
            · exact ok_root_10_2_4_b14
            · exact ok_root_10_2_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3581)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2984)
            · exact ok_root_10_2_4_b16
            · exact ok_root_10_2_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
            · exact ok_root_10_2_4_b18
            · exact ok_root_10_2_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3582)
            · exact ok_root_10_2_4_b20
            · exact ok_root_10_2_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3615)
            · exact ok_root_10_2_4_b22
            · exact ok_root_10_2_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
            · exact ok_root_10_2_4_b24
            · exact ok_root_10_2_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4006)
            · exact ok_root_10_2_4_b26
            · exact ok_root_10_2_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4243)
            · exact ok_root_10_2_4_b28
            · exact ok_root_10_2_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4305)
            · exact ok_root_10_2_4_b30
            · exact ok_root_10_2_4_b31

private theorem ok_root_10_2_5 : run_root_10_2 T5_5 suffix4418 = some suffix4445 := by decide +kernel

private theorem ok_root_10_2_6 : run_root_10_2 T5_6 suffix4445 = some suffix4445 := by decide +kernel

private theorem ok_root_10_2_7 : run_root_10_2 T5_7 suffix4445 = some suffix4445 := by decide +kernel

private theorem ok_root_10_2_8 : run_root_10_2 T5_8 suffix4445 = some suffix4445 := by decide +kernel

private theorem ok_root_10_2_9 : run_root_10_2 T5_9 suffix4445 = some suffix4445 := by decide +kernel

private theorem ok_root_10_2_10 : run_root_10_2 T5_10 suffix4445 = some suffix4445 := by decide +kernel

private theorem ok_root_10_2_11 : run_root_10_2 T5_11 suffix4445 = some suffix4445 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix2185 = some suffix4445 := by
  have h12 : allH [] run_root_10_2 suffix4445 = some suffix4445 := rfl
  have h11 := prepend (f := run_root_10_2) ok_root_10_2_11 h12
  have h10 := prepend (f := run_root_10_2) ok_root_10_2_10 h11
  have h9 := prepend (f := run_root_10_2) ok_root_10_2_9 h10
  have h8 := prepend (f := run_root_10_2) ok_root_10_2_8 h9
  have h7 := prepend (f := run_root_10_2) ok_root_10_2_7 h8
  have h6 := prepend (f := run_root_10_2) ok_root_10_2_6 h7
  have h5 := prepend (f := run_root_10_2) ok_root_10_2_5 h6
  have h4 := prepend (f := run_root_10_2) ok_root_10_2_4 h5
  have h3 := prepend (f := run_root_10_2) ok_root_10_2_3 h4
  have h2 := prepend (f := run_root_10_2) ok_root_10_2_2 h3
  have h1 := prepend (f := run_root_10_2) ok_root_10_2_1 h2
  have h0 := prepend (f := run_root_10_2) ok_root_10_2_0 h1
  exact h0

private noncomputable def run_root_10_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_10.v).add T4_3.v).add v.v) T1_10 T2_1 T3_10 T4_3 v

private theorem ok_root_10_3_0 : run_root_10_3 T5_0 suffix4445 = some suffix4445 := by decide +kernel

private theorem ok_root_10_3_1 : run_root_10_3 T5_1 suffix4445 = some suffix4445 := by decide +kernel

private theorem ok_root_10_3_2 : run_root_10_3 T5_2 suffix4445 = some suffix4446 := by decide +kernel

private theorem ok_root_10_3_3 : run_root_10_3 T5_3 suffix4446 = some suffix4492 := by decide +kernel

private theorem ok_root_10_3_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.l T4_3.l T5_4.l suffix4493 = some suffix4594 := by decide +kernel

private theorem ok_root_10_3_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.l T4_3.l T5_4.r suffix4594 = some suffix4696 := by decide +kernel

private theorem ok_root_10_3_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.l T4_3.r T5_4.l suffix4696 = some suffix4697 := by decide +kernel

private theorem ok_root_10_3_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.l T4_3.r T5_4.r suffix4697 = some suffix4698 := by decide +kernel

private theorem ok_root_10_3_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.r T4_3.l T5_4.l suffix4698 = some suffix4703 := by decide +kernel

private theorem ok_root_10_3_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.r T4_3.l T5_4.r suffix4703 = some suffix4713 := by decide +kernel

private theorem ok_root_10_3_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.r T4_3.r T5_4.l suffix4713 = some suffix4713 := by decide +kernel

private theorem ok_root_10_3_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.r T4_3.r T5_4.r suffix4713 = some suffix4714 := by decide +kernel

private theorem ok_root_10_3_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.l T4_3.l T5_4.l suffix4714 = some suffix4858 := by decide +kernel

private theorem ok_root_10_3_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.l T4_3.l T5_4.r suffix4858 = some suffix4929 := by decide +kernel

private theorem ok_root_10_3_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.l T4_3.r T5_4.l suffix4929 = some suffix4932 := by decide +kernel

private theorem ok_root_10_3_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.l T4_3.r T5_4.r suffix4932 = some suffix4933 := by decide +kernel

private theorem ok_root_10_3_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.r T4_3.l T5_4.l suffix4933 = some suffix4942 := by decide +kernel

private theorem ok_root_10_3_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.r T4_3.l T5_4.r suffix4942 = some suffix4952 := by decide +kernel

private theorem ok_root_10_3_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.r T4_3.r T5_4.l suffix4952 = some suffix4953 := by decide +kernel

private theorem ok_root_10_3_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.r T4_3.r T5_4.r suffix4953 = some suffix4954 := by decide +kernel

private theorem ok_root_10_3_4_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.l.l suffix4955 = some suffix4956 := by decide +kernel

private theorem ok_root_10_3_4_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.l.r suffix4956 = some suffix4989 := by decide +kernel

private theorem ok_root_10_3_4_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.l.l suffix4989 = some suffix4990 := by decide +kernel

private theorem ok_root_10_3_4_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.l.r suffix4990 = some suffix4991 := by decide +kernel

private theorem ok_root_10_3_4_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.l.l suffix4991 = some suffix4992 := by decide +kernel

private theorem ok_root_10_3_4_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.l.r suffix4992 = some suffix5022 := by decide +kernel

private theorem ok_root_10_3_4_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.r T5_4.l.l suffix5022 = some suffix5023 := by decide +kernel

private theorem ok_root_10_3_4_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.r T5_4.l.r suffix5023 = some suffix5034 := by decide +kernel

private theorem ok_root_10_3_4_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.l T5_4.l.l suffix5034 = some suffix5067 := by decide +kernel

private theorem ok_root_10_3_4_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.l T5_4.l.r suffix5067 = some suffix5100 := by decide +kernel

private theorem ok_root_10_3_4_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.r T5_4.l.l suffix5100 = some suffix5101 := by decide +kernel

private theorem ok_root_10_3_4_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.r T5_4.l.r suffix5101 = some suffix5134 := by decide +kernel

private theorem ok_root_10_3_4_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.l T5_4.l.l suffix5134 = some suffix5165 := by decide +kernel

private theorem ok_root_10_3_4_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.l T5_4.l.r suffix5165 = some suffix5198 := by decide +kernel

private theorem ok_root_10_3_4_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.r T5_4.l.l suffix5198 = some suffix5214 := by decide +kernel

private theorem ok_root_10_3_4_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.r T5_4.l.r suffix5214 = some suffix5244 := by decide +kernel

private theorem ok_root_10_3_4_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.l T5_4.l.l suffix5244 = some suffix5245 := by decide +kernel

private theorem ok_root_10_3_4_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.l T5_4.l.r suffix5245 = some suffix5274 := by decide +kernel

private theorem ok_root_10_3_4_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.r T5_4.l.l suffix5274 = some suffix5275 := by decide +kernel

private theorem ok_root_10_3_4_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.r T5_4.l.r suffix5275 = some suffix5292 := by decide +kernel

private theorem ok_root_10_3_4_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.l T5_4.l.l suffix5292 = some suffix5293 := by decide +kernel

private theorem ok_root_10_3_4_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.l T5_4.l.r suffix5293 = some suffix5319 := by decide +kernel

private theorem ok_root_10_3_4_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.r T5_4.l.l suffix5319 = some suffix5320 := by decide +kernel

private theorem ok_root_10_3_4_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.r T5_4.l.r suffix5320 = some suffix5338 := by decide +kernel

private theorem ok_root_10_3_4_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.l T5_4.l.l suffix5338 = some suffix5367 := by decide +kernel

private theorem ok_root_10_3_4_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.l T5_4.l.r suffix5367 = some suffix5400 := by decide +kernel

private theorem ok_root_10_3_4_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.r T5_4.l.l suffix5400 = some suffix5401 := by decide +kernel

private theorem ok_root_10_3_4_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.r T5_4.l.r suffix5401 = some suffix5434 := by decide +kernel

private theorem ok_root_10_3_4_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.l T5_4.l.l suffix5434 = some suffix5455 := by decide +kernel

private theorem ok_root_10_3_4_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.l T5_4.l.r suffix5455 = some suffix5488 := by decide +kernel

private theorem ok_root_10_3_4_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.r T5_4.l.l suffix5488 = some suffix5507 := by decide +kernel

private theorem ok_root_10_3_4_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.r T5_4.l.r suffix5507 = some suffix5540 := by decide +kernel

private theorem ok_root_10_3_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.l T4_3.l T5_4.l suffix4954 = some suffix5540 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.l T3_10.l T4_3.l T5_4.l suffix4955 = some suffix5540
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5034)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4991)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4956)
            · exact ok_root_10_3_4_b16_b0
            · exact ok_root_10_3_4_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4990)
            · exact ok_root_10_3_4_b16_b2
            · exact ok_root_10_3_4_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4992)
            · exact ok_root_10_3_4_b16_b4
            · exact ok_root_10_3_4_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5023)
            · exact ok_root_10_3_4_b16_b6
            · exact ok_root_10_3_4_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5134)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
            · exact ok_root_10_3_4_b16_b8
            · exact ok_root_10_3_4_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5101)
            · exact ok_root_10_3_4_b16_b10
            · exact ok_root_10_3_4_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5165)
            · exact ok_root_10_3_4_b16_b12
            · exact ok_root_10_3_4_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5214)
            · exact ok_root_10_3_4_b16_b14
            · exact ok_root_10_3_4_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5292)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5245)
            · exact ok_root_10_3_4_b16_b16
            · exact ok_root_10_3_4_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5275)
            · exact ok_root_10_3_4_b16_b18
            · exact ok_root_10_3_4_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5293)
            · exact ok_root_10_3_4_b16_b20
            · exact ok_root_10_3_4_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5320)
            · exact ok_root_10_3_4_b16_b22
            · exact ok_root_10_3_4_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5367)
            · exact ok_root_10_3_4_b16_b24
            · exact ok_root_10_3_4_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
            · exact ok_root_10_3_4_b16_b26
            · exact ok_root_10_3_4_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5455)
            · exact ok_root_10_3_4_b16_b28
            · exact ok_root_10_3_4_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5507)
            · exact ok_root_10_3_4_b16_b30
            · exact ok_root_10_3_4_b16_b31

private theorem ok_root_10_3_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.l suffix5541 = some suffix5574 := by decide +kernel

private theorem ok_root_10_3_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.r suffix5574 = some suffix5591 := by decide +kernel

private theorem ok_root_10_3_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.l suffix5591 = some suffix5612 := by decide +kernel

private theorem ok_root_10_3_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.r suffix5612 = some suffix5613 := by decide +kernel

private theorem ok_root_10_3_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.l suffix5613 = some suffix5646 := by decide +kernel

private theorem ok_root_10_3_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.r suffix5646 = some suffix5675 := by decide +kernel

private theorem ok_root_10_3_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.r T5_4.r.l suffix5675 = some suffix5701 := by decide +kernel

private theorem ok_root_10_3_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.r T5_4.r.r suffix5701 = some suffix5724 := by decide +kernel

private theorem ok_root_10_3_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.l T5_4.r.l suffix5724 = some suffix5757 := by decide +kernel

private theorem ok_root_10_3_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.l T5_4.r.r suffix5757 = some suffix5785 := by decide +kernel

private theorem ok_root_10_3_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.r T5_4.r.l suffix5785 = some suffix5818 := by decide +kernel

private theorem ok_root_10_3_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.r T5_4.r.r suffix5818 = some suffix5842 := by decide +kernel

private theorem ok_root_10_3_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.l T5_4.r.l suffix5842 = some suffix5875 := by decide +kernel

private theorem ok_root_10_3_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.l T5_4.r.r suffix5875 = some suffix5908 := by decide +kernel

private theorem ok_root_10_3_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.r T5_4.r.l suffix5908 = some suffix5941 := by decide +kernel

private theorem ok_root_10_3_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.r T5_4.r.r suffix5941 = some suffix5974 := by decide +kernel

private theorem ok_root_10_3_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.l suffix5974 = some suffix6006 := by decide +kernel

private theorem ok_root_10_3_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.r suffix6006 = some suffix6023 := by decide +kernel

private theorem ok_root_10_3_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.l suffix6023 = some suffix6050 := by decide +kernel

private theorem ok_root_10_3_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.r suffix6050 = some suffix6067 := by decide +kernel

private theorem ok_root_10_3_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.l suffix6067 = some suffix6100 := by decide +kernel

private theorem ok_root_10_3_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.r suffix6100 = some suffix6130 := by decide +kernel

private theorem ok_root_10_3_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.r T5_4.r.l suffix6130 = some suffix6162 := by decide +kernel

private theorem ok_root_10_3_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.r T5_4.r.r suffix6162 = some suffix6195 := by decide +kernel

private theorem ok_root_10_3_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.l T5_4.r.l suffix6195 = some suffix6228 := by decide +kernel

private theorem ok_root_10_3_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.l T5_4.r.r suffix6228 = some suffix6260 := by decide +kernel

private theorem ok_root_10_3_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.r T5_4.r.l suffix6260 = some suffix6293 := by decide +kernel

private theorem ok_root_10_3_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.r T5_4.r.r suffix6293 = some suffix6326 := by decide +kernel

private theorem ok_root_10_3_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.l T5_4.r.l suffix6326 = some suffix6359 := by decide +kernel

private theorem ok_root_10_3_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.l T5_4.r.r suffix6359 = some suffix6392 := by decide +kernel

private theorem ok_root_10_3_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.r T5_4.r.l suffix6392 = some suffix6425 := by decide +kernel

private theorem ok_root_10_3_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.r T5_4.r.r suffix6425 = some suffix6458 := by decide +kernel

private theorem ok_root_10_3_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.r T2_1.l T3_10.l T4_3.l T5_4.r suffix5540 = some suffix6458 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.l T3_10.l T4_3.l T5_4.r suffix5541 = some suffix6458
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5974)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5724)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5574)
            · exact ok_root_10_3_4_b17_b0
            · exact ok_root_10_3_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5612)
            · exact ok_root_10_3_4_b17_b2
            · exact ok_root_10_3_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
            · exact ok_root_10_3_4_b17_b4
            · exact ok_root_10_3_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5701)
            · exact ok_root_10_3_4_b17_b6
            · exact ok_root_10_3_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5757)
            · exact ok_root_10_3_4_b17_b8
            · exact ok_root_10_3_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5818)
            · exact ok_root_10_3_4_b17_b10
            · exact ok_root_10_3_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5875)
            · exact ok_root_10_3_4_b17_b12
            · exact ok_root_10_3_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5941)
            · exact ok_root_10_3_4_b17_b14
            · exact ok_root_10_3_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6195)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6067)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6006)
            · exact ok_root_10_3_4_b17_b16
            · exact ok_root_10_3_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6050)
            · exact ok_root_10_3_4_b17_b18
            · exact ok_root_10_3_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6100)
            · exact ok_root_10_3_4_b17_b20
            · exact ok_root_10_3_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6162)
            · exact ok_root_10_3_4_b17_b22
            · exact ok_root_10_3_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6228)
            · exact ok_root_10_3_4_b17_b24
            · exact ok_root_10_3_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6293)
            · exact ok_root_10_3_4_b17_b26
            · exact ok_root_10_3_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6359)
            · exact ok_root_10_3_4_b17_b28
            · exact ok_root_10_3_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6425)
            · exact ok_root_10_3_4_b17_b30
            · exact ok_root_10_3_4_b17_b31

private theorem ok_root_10_3_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.l T4_3.r T5_4.l suffix6458 = some suffix6490 := by decide +kernel

private theorem ok_root_10_3_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_1.l T3_10.l T4_3.r T5_4.r suffix6490 = some suffix6642 := by decide +kernel

private theorem ok_root_10_3_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.r T4_3.l T5_4.l suffix6642 = some suffix6760 := by decide +kernel

private theorem ok_root_10_3_4_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.r.l T4_3.l.l T5_4.r.l suffix6761 = some suffix6784 := by decide +kernel

private theorem ok_root_10_3_4_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.r.l T4_3.l.l T5_4.r.r suffix6784 = some suffix6804 := by decide +kernel

private theorem ok_root_10_3_4_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.r.l T4_3.l.r T5_4.r.l suffix6804 = some suffix6814 := by decide +kernel

private theorem ok_root_10_3_4_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.r.l T4_3.l.r T5_4.r.r suffix6814 = some suffix6826 := by decide +kernel

private theorem ok_root_10_3_4_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.r.r T4_3.l.l T5_4.r.l suffix6826 = some suffix6827 := by decide +kernel

private theorem ok_root_10_3_4_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.r.r T4_3.l.l T5_4.r.r suffix6827 = some suffix6828 := by decide +kernel

private theorem ok_root_10_3_4_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.r.r T4_3.l.r T5_4.r.l suffix6828 = some suffix6828 := by decide +kernel

private theorem ok_root_10_3_4_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.r.r T4_3.l.r T5_4.r.r suffix6828 = some suffix6829 := by decide +kernel

private theorem ok_root_10_3_4_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.r.l T4_3.l.l T5_4.r.l suffix6829 = some suffix6862 := by decide +kernel

private theorem ok_root_10_3_4_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.r.l T4_3.l.l T5_4.r.r suffix6862 = some suffix6894 := by decide +kernel

private theorem ok_root_10_3_4_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.r.l T4_3.l.r T5_4.r.l suffix6894 = some suffix6924 := by decide +kernel

private theorem ok_root_10_3_4_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.r.l T4_3.l.r T5_4.r.r suffix6924 = some suffix6955 := by decide +kernel

private theorem ok_root_10_3_4_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.r.r T4_3.l.l T5_4.r.l suffix6955 = some suffix6956 := by decide +kernel

private theorem ok_root_10_3_4_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.r.r T4_3.l.l T5_4.r.r suffix6956 = some suffix6957 := by decide +kernel

private theorem ok_root_10_3_4_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.r.r T4_3.l.r T5_4.r.l suffix6957 = some suffix6958 := by decide +kernel

private theorem ok_root_10_3_4_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.r.r T4_3.l.r T5_4.r.r suffix6958 = some suffix6959 := by decide +kernel

private theorem ok_root_10_3_4_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.l T3_10.r.l T4_3.l.l T5_4.r.l suffix6959 = some suffix6981 := by decide +kernel

private theorem ok_root_10_3_4_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.l T3_10.r.l T4_3.l.l T5_4.r.r suffix6981 = some suffix7005 := by decide +kernel

private theorem ok_root_10_3_4_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.l T3_10.r.l T4_3.l.r T5_4.r.l suffix7005 = some suffix7023 := by decide +kernel

private theorem ok_root_10_3_4_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.l T3_10.r.l T4_3.l.r T5_4.r.r suffix7023 = some suffix7048 := by decide +kernel

private theorem ok_root_10_3_4_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.l T3_10.r.r T4_3.l.l T5_4.r.l suffix7048 = some suffix7049 := by decide +kernel

private theorem ok_root_10_3_4_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.l T3_10.r.r T4_3.l.l T5_4.r.r suffix7049 = some suffix7050 := by decide +kernel

private theorem ok_root_10_3_4_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.l T3_10.r.r T4_3.l.r T5_4.r.l suffix7050 = some suffix7051 := by decide +kernel

private theorem ok_root_10_3_4_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.l T3_10.r.r T4_3.l.r T5_4.r.r suffix7051 = some suffix7052 := by decide +kernel

private theorem ok_root_10_3_4_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.r T3_10.r.l T4_3.l.l T5_4.r.l suffix7052 = some suffix7085 := by decide +kernel

private theorem ok_root_10_3_4_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.r T3_10.r.l T4_3.l.l T5_4.r.r suffix7085 = some suffix7118 := by decide +kernel

private theorem ok_root_10_3_4_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.r T3_10.r.l T4_3.l.r T5_4.r.l suffix7118 = some suffix7151 := by decide +kernel

private theorem ok_root_10_3_4_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.r T3_10.r.l T4_3.l.r T5_4.r.r suffix7151 = some suffix7184 := by decide +kernel

private theorem ok_root_10_3_4_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.r T3_10.r.r T4_3.l.l T5_4.r.l suffix7184 = some suffix7185 := by decide +kernel

private theorem ok_root_10_3_4_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.r T3_10.r.r T4_3.l.l T5_4.r.r suffix7185 = some suffix7186 := by decide +kernel

private theorem ok_root_10_3_4_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.l.r T3_10.r.r T4_3.l.r T5_4.r.l suffix7186 = some suffix7187 := by decide +kernel

private theorem ok_root_10_3_4_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.l.r T3_10.r.r T4_3.l.r T5_4.r.r suffix7187 = some suffix7188 := by decide +kernel

private theorem ok_root_10_3_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.r T2_1.l T3_10.r T4_3.l T5_4.r suffix6760 = some suffix7188 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.l T3_10.r T4_3.l T5_4.r suffix6761 = some suffix7188
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6784)
            · exact ok_root_10_3_4_b21_b0
            · exact ok_root_10_3_4_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6814)
            · exact ok_root_10_3_4_b21_b2
            · exact ok_root_10_3_4_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6827)
            · exact ok_root_10_3_4_b21_b4
            · exact ok_root_10_3_4_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6828)
            · exact ok_root_10_3_4_b21_b6
            · exact ok_root_10_3_4_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6862)
            · exact ok_root_10_3_4_b21_b8
            · exact ok_root_10_3_4_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6924)
            · exact ok_root_10_3_4_b21_b10
            · exact ok_root_10_3_4_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6956)
            · exact ok_root_10_3_4_b21_b12
            · exact ok_root_10_3_4_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
            · exact ok_root_10_3_4_b21_b14
            · exact ok_root_10_3_4_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7048)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6981)
            · exact ok_root_10_3_4_b21_b16
            · exact ok_root_10_3_4_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7023)
            · exact ok_root_10_3_4_b21_b18
            · exact ok_root_10_3_4_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7049)
            · exact ok_root_10_3_4_b21_b20
            · exact ok_root_10_3_4_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7051)
            · exact ok_root_10_3_4_b21_b22
            · exact ok_root_10_3_4_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7184)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7085)
            · exact ok_root_10_3_4_b21_b24
            · exact ok_root_10_3_4_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7151)
            · exact ok_root_10_3_4_b21_b26
            · exact ok_root_10_3_4_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7185)
            · exact ok_root_10_3_4_b21_b28
            · exact ok_root_10_3_4_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7187)
            · exact ok_root_10_3_4_b21_b30
            · exact ok_root_10_3_4_b21_b31

private theorem ok_root_10_3_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.r T4_3.r T5_4.l suffix7188 = some suffix7191 := by decide +kernel

private theorem ok_root_10_3_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_1.l T3_10.r T4_3.r T5_4.r suffix7191 = some suffix7272 := by decide +kernel

private theorem ok_root_10_3_4_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.l suffix7273 = some suffix7306 := by decide +kernel

private theorem ok_root_10_3_4_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.r suffix7306 = some suffix7339 := by decide +kernel

private theorem ok_root_10_3_4_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.l suffix7339 = some suffix7340 := by decide +kernel

private theorem ok_root_10_3_4_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.r suffix7340 = some suffix7373 := by decide +kernel

private theorem ok_root_10_3_4_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.l suffix7373 = some suffix7406 := by decide +kernel

private theorem ok_root_10_3_4_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.r suffix7406 = some suffix7439 := by decide +kernel

private theorem ok_root_10_3_4_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.l suffix7439 = some suffix7469 := by decide +kernel

private theorem ok_root_10_3_4_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.r suffix7469 = some suffix7502 := by decide +kernel

private theorem ok_root_10_3_4_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.l suffix7502 = some suffix7528 := by decide +kernel

private theorem ok_root_10_3_4_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.r suffix7528 = some suffix7561 := by decide +kernel

private theorem ok_root_10_3_4_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.l suffix7561 = some suffix7562 := by decide +kernel

private theorem ok_root_10_3_4_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.r suffix7562 = some suffix7595 := by decide +kernel

private theorem ok_root_10_3_4_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.l suffix7595 = some suffix7628 := by decide +kernel

private theorem ok_root_10_3_4_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.r suffix7628 = some suffix7661 := by decide +kernel

private theorem ok_root_10_3_4_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.l suffix7661 = some suffix7691 := by decide +kernel

private theorem ok_root_10_3_4_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.r suffix7691 = some suffix7724 := by decide +kernel

private theorem ok_root_10_3_4_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.l suffix7724 = some suffix7756 := by decide +kernel

private theorem ok_root_10_3_4_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.r suffix7756 = some suffix7789 := by decide +kernel

private theorem ok_root_10_3_4_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.l suffix7789 = some suffix7822 := by decide +kernel

private theorem ok_root_10_3_4_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.r suffix7822 = some suffix7855 := by decide +kernel

private theorem ok_root_10_3_4_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.l suffix7855 = some suffix7886 := by decide +kernel

private theorem ok_root_10_3_4_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.r suffix7886 = some suffix7919 := by decide +kernel

private theorem ok_root_10_3_4_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.l suffix7919 = some suffix7951 := by decide +kernel

private theorem ok_root_10_3_4_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.r suffix7951 = some suffix7984 := by decide +kernel

private theorem ok_root_10_3_4_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.l suffix7984 = some suffix7998 := by decide +kernel

private theorem ok_root_10_3_4_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.r suffix7998 = some suffix8030 := by decide +kernel

private theorem ok_root_10_3_4_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.l suffix8030 = some suffix8031 := by decide +kernel

private theorem ok_root_10_3_4_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.r suffix8031 = some suffix8064 := by decide +kernel

private theorem ok_root_10_3_4_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.l suffix8064 = some suffix8091 := by decide +kernel

private theorem ok_root_10_3_4_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.r suffix8091 = some suffix8124 := by decide +kernel

private theorem ok_root_10_3_4_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.l suffix8124 = some suffix8157 := by decide +kernel

private theorem ok_root_10_3_4_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.r suffix8157 = some suffix8190 := by decide +kernel

private theorem ok_root_10_3_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.l T4_3.l T5_4.l suffix7272 = some suffix8190 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_10.l T4_3.l T5_4.l suffix7273 = some suffix8190
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7724)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7502)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7306)
            · exact ok_root_10_3_4_b24_b0
            · exact ok_root_10_3_4_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7340)
            · exact ok_root_10_3_4_b24_b2
            · exact ok_root_10_3_4_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7406)
            · exact ok_root_10_3_4_b24_b4
            · exact ok_root_10_3_4_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
            · exact ok_root_10_3_4_b24_b6
            · exact ok_root_10_3_4_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7595)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7528)
            · exact ok_root_10_3_4_b24_b8
            · exact ok_root_10_3_4_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7562)
            · exact ok_root_10_3_4_b24_b10
            · exact ok_root_10_3_4_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7628)
            · exact ok_root_10_3_4_b24_b12
            · exact ok_root_10_3_4_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7691)
            · exact ok_root_10_3_4_b24_b14
            · exact ok_root_10_3_4_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7984)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7855)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7756)
            · exact ok_root_10_3_4_b24_b16
            · exact ok_root_10_3_4_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7822)
            · exact ok_root_10_3_4_b24_b18
            · exact ok_root_10_3_4_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7886)
            · exact ok_root_10_3_4_b24_b20
            · exact ok_root_10_3_4_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
            · exact ok_root_10_3_4_b24_b22
            · exact ok_root_10_3_4_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8064)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7998)
            · exact ok_root_10_3_4_b24_b24
            · exact ok_root_10_3_4_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8031)
            · exact ok_root_10_3_4_b24_b26
            · exact ok_root_10_3_4_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8091)
            · exact ok_root_10_3_4_b24_b28
            · exact ok_root_10_3_4_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8157)
            · exact ok_root_10_3_4_b24_b30
            · exact ok_root_10_3_4_b24_b31

private theorem ok_root_10_3_4_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.l suffix8191 = some suffix8224 := by decide +kernel

private theorem ok_root_10_3_4_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.r suffix8224 = some suffix8244 := by decide +kernel

private theorem ok_root_10_3_4_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.l suffix8244 = some suffix8277 := by decide +kernel

private theorem ok_root_10_3_4_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.r suffix8277 = some suffix8301 := by decide +kernel

private theorem ok_root_10_3_4_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.l suffix8301 = some suffix8334 := by decide +kernel

private theorem ok_root_10_3_4_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.r suffix8334 = some suffix8367 := by decide +kernel

private theorem ok_root_10_3_4_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.l suffix8367 = some suffix8400 := by decide +kernel

private theorem ok_root_10_3_4_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.r suffix8400 = some suffix8433 := by decide +kernel

private theorem ok_root_10_3_4_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.l suffix8433 = some suffix8462 := by decide +kernel

private theorem ok_root_10_3_4_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.r suffix8462 = some suffix8472 := by decide +kernel

private theorem ok_root_10_3_4_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.l suffix8472 = some suffix8501 := by decide +kernel

private theorem ok_root_10_3_4_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.r suffix8501 = some suffix8502 := by decide +kernel

private theorem ok_root_10_3_4_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.l suffix8502 = some suffix8535 := by decide +kernel

private theorem ok_root_10_3_4_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.r suffix8535 = some suffix8559 := by decide +kernel

private theorem ok_root_10_3_4_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.l suffix8559 = some suffix8592 := by decide +kernel

private theorem ok_root_10_3_4_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.r suffix8592 = some suffix8620 := by decide +kernel

private theorem ok_root_10_3_4_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.l suffix8620 = some suffix8653 := by decide +kernel

private theorem ok_root_10_3_4_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.r suffix8653 = some suffix8686 := by decide +kernel

private theorem ok_root_10_3_4_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.l suffix8686 = some suffix8719 := by decide +kernel

private theorem ok_root_10_3_4_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.r suffix8719 = some suffix8752 := by decide +kernel

private theorem ok_root_10_3_4_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.l suffix8752 = some suffix8785 := by decide +kernel

private theorem ok_root_10_3_4_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.r suffix8785 = some suffix8818 := by decide +kernel

private theorem ok_root_10_3_4_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.l suffix8818 = some suffix8851 := by decide +kernel

private theorem ok_root_10_3_4_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.r suffix8851 = some suffix8884 := by decide +kernel

private theorem ok_root_10_3_4_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.l suffix8884 = some suffix8917 := by decide +kernel

private theorem ok_root_10_3_4_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.r suffix8917 = some suffix8940 := by decide +kernel

private theorem ok_root_10_3_4_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.l suffix8940 = some suffix8973 := by decide +kernel

private theorem ok_root_10_3_4_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.r suffix8973 = some suffix9004 := by decide +kernel

private theorem ok_root_10_3_4_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.l suffix9004 = some suffix9037 := by decide +kernel

private theorem ok_root_10_3_4_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.r suffix9037 = some suffix9070 := by decide +kernel

private theorem ok_root_10_3_4_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.l suffix9070 = some suffix9103 := by decide +kernel

private theorem ok_root_10_3_4_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.r suffix9103 = some suffix9136 := by decide +kernel

private theorem ok_root_10_3_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.l T4_3.l T5_4.r suffix8190 = some suffix9136 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_10.l T4_3.l T5_4.r suffix8191 = some suffix9136
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8620)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8433)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8224)
            · exact ok_root_10_3_4_b25_b0
            · exact ok_root_10_3_4_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8277)
            · exact ok_root_10_3_4_b25_b2
            · exact ok_root_10_3_4_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
            · exact ok_root_10_3_4_b25_b4
            · exact ok_root_10_3_4_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8400)
            · exact ok_root_10_3_4_b25_b6
            · exact ok_root_10_3_4_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8462)
            · exact ok_root_10_3_4_b25_b8
            · exact ok_root_10_3_4_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8501)
            · exact ok_root_10_3_4_b25_b10
            · exact ok_root_10_3_4_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8535)
            · exact ok_root_10_3_4_b25_b12
            · exact ok_root_10_3_4_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8592)
            · exact ok_root_10_3_4_b25_b14
            · exact ok_root_10_3_4_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8884)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8752)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8653)
            · exact ok_root_10_3_4_b25_b16
            · exact ok_root_10_3_4_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8719)
            · exact ok_root_10_3_4_b25_b18
            · exact ok_root_10_3_4_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8785)
            · exact ok_root_10_3_4_b25_b20
            · exact ok_root_10_3_4_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8851)
            · exact ok_root_10_3_4_b25_b22
            · exact ok_root_10_3_4_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8917)
            · exact ok_root_10_3_4_b25_b24
            · exact ok_root_10_3_4_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8973)
            · exact ok_root_10_3_4_b25_b26
            · exact ok_root_10_3_4_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9037)
            · exact ok_root_10_3_4_b25_b28
            · exact ok_root_10_3_4_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9103)
            · exact ok_root_10_3_4_b25_b30
            · exact ok_root_10_3_4_b25_b31

private theorem ok_root_10_3_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.l T4_3.r T5_4.l suffix9136 = some suffix9309 := by decide +kernel

private theorem ok_root_10_3_4_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.l suffix9310 = some suffix9311 := by decide +kernel

private theorem ok_root_10_3_4_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.r suffix9311 = some suffix9312 := by decide +kernel

private theorem ok_root_10_3_4_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.l suffix9312 = some suffix9312 := by decide +kernel

private theorem ok_root_10_3_4_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.r suffix9312 = some suffix9312 := by decide +kernel

private theorem ok_root_10_3_4_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.l suffix9312 = some suffix9313 := by decide +kernel

private theorem ok_root_10_3_4_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.r suffix9313 = some suffix9314 := by decide +kernel

private theorem ok_root_10_3_4_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.l suffix9314 = some suffix9315 := by decide +kernel

private theorem ok_root_10_3_4_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.r suffix9315 = some suffix9316 := by decide +kernel

private theorem ok_root_10_3_4_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.l suffix9316 = some suffix9317 := by decide +kernel

private theorem ok_root_10_3_4_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.r suffix9317 = some suffix9318 := by decide +kernel

private theorem ok_root_10_3_4_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.l suffix9318 = some suffix9318 := by decide +kernel

private theorem ok_root_10_3_4_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.r suffix9318 = some suffix9318 := by decide +kernel

private theorem ok_root_10_3_4_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.l suffix9318 = some suffix9319 := by decide +kernel

private theorem ok_root_10_3_4_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.r suffix9319 = some suffix9320 := by decide +kernel

private theorem ok_root_10_3_4_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.l suffix9320 = some suffix9321 := by decide +kernel

private theorem ok_root_10_3_4_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.r suffix9321 = some suffix9322 := by decide +kernel

private theorem ok_root_10_3_4_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.l suffix9322 = some suffix9355 := by decide +kernel

private theorem ok_root_10_3_4_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.r suffix9355 = some suffix9386 := by decide +kernel

private theorem ok_root_10_3_4_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.l suffix9386 = some suffix9387 := by decide +kernel

private theorem ok_root_10_3_4_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.r suffix9387 = some suffix9388 := by decide +kernel

private theorem ok_root_10_3_4_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.l suffix9388 = some suffix9421 := by decide +kernel

private theorem ok_root_10_3_4_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.r suffix9421 = some suffix9454 := by decide +kernel

private theorem ok_root_10_3_4_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.l suffix9454 = some suffix9455 := by decide +kernel

private theorem ok_root_10_3_4_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.r suffix9455 = some suffix9456 := by decide +kernel

private theorem ok_root_10_3_4_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.l suffix9456 = some suffix9489 := by decide +kernel

private theorem ok_root_10_3_4_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.r suffix9489 = some suffix9514 := by decide +kernel

private theorem ok_root_10_3_4_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.l suffix9514 = some suffix9515 := by decide +kernel

private theorem ok_root_10_3_4_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.r suffix9515 = some suffix9516 := by decide +kernel

private theorem ok_root_10_3_4_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.l suffix9516 = some suffix9549 := by decide +kernel

private theorem ok_root_10_3_4_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.r suffix9549 = some suffix9582 := by decide +kernel

private theorem ok_root_10_3_4_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.l suffix9582 = some suffix9583 := by decide +kernel

private theorem ok_root_10_3_4_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.r suffix9583 = some suffix9584 := by decide +kernel

private theorem ok_root_10_3_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.l T4_3.r T5_4.r suffix9309 = some suffix9584 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_10.l T4_3.r T5_4.r suffix9310 = some suffix9584
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9322)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9316)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9311)
            · exact ok_root_10_3_4_b27_b0
            · exact ok_root_10_3_4_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9312)
            · exact ok_root_10_3_4_b27_b2
            · exact ok_root_10_3_4_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9313)
            · exact ok_root_10_3_4_b27_b4
            · exact ok_root_10_3_4_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9315)
            · exact ok_root_10_3_4_b27_b6
            · exact ok_root_10_3_4_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9317)
            · exact ok_root_10_3_4_b27_b8
            · exact ok_root_10_3_4_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9318)
            · exact ok_root_10_3_4_b27_b10
            · exact ok_root_10_3_4_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9319)
            · exact ok_root_10_3_4_b27_b12
            · exact ok_root_10_3_4_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9321)
            · exact ok_root_10_3_4_b27_b14
            · exact ok_root_10_3_4_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9456)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9388)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9355)
            · exact ok_root_10_3_4_b27_b16
            · exact ok_root_10_3_4_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9387)
            · exact ok_root_10_3_4_b27_b18
            · exact ok_root_10_3_4_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9421)
            · exact ok_root_10_3_4_b27_b20
            · exact ok_root_10_3_4_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9455)
            · exact ok_root_10_3_4_b27_b22
            · exact ok_root_10_3_4_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9516)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9489)
            · exact ok_root_10_3_4_b27_b24
            · exact ok_root_10_3_4_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9515)
            · exact ok_root_10_3_4_b27_b26
            · exact ok_root_10_3_4_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9549)
            · exact ok_root_10_3_4_b27_b28
            · exact ok_root_10_3_4_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9583)
            · exact ok_root_10_3_4_b27_b30
            · exact ok_root_10_3_4_b27_b31

private theorem ok_root_10_3_4_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.l.l suffix9585 = some suffix9586 := by decide +kernel

private theorem ok_root_10_3_4_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.l.r suffix9586 = some suffix9619 := by decide +kernel

private theorem ok_root_10_3_4_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.l.l suffix9619 = some suffix9620 := by decide +kernel

private theorem ok_root_10_3_4_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.l.r suffix9620 = some suffix9651 := by decide +kernel

private theorem ok_root_10_3_4_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.l.l suffix9651 = some suffix9651 := by decide +kernel

private theorem ok_root_10_3_4_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.l.r suffix9651 = some suffix9652 := by decide +kernel

private theorem ok_root_10_3_4_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.l.l suffix9652 = some suffix9652 := by decide +kernel

private theorem ok_root_10_3_4_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.l.r suffix9652 = some suffix9653 := by decide +kernel

private theorem ok_root_10_3_4_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.l.l suffix9653 = some suffix9654 := by decide +kernel

private theorem ok_root_10_3_4_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.l.r suffix9654 = some suffix9686 := by decide +kernel

private theorem ok_root_10_3_4_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.l.l suffix9686 = some suffix9697 := by decide +kernel

private theorem ok_root_10_3_4_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.l.r suffix9697 = some suffix9728 := by decide +kernel

private theorem ok_root_10_3_4_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.l.l suffix9728 = some suffix9728 := by decide +kernel

private theorem ok_root_10_3_4_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.l.r suffix9728 = some suffix9729 := by decide +kernel

private theorem ok_root_10_3_4_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.l.l suffix9729 = some suffix9729 := by decide +kernel

private theorem ok_root_10_3_4_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.l.r suffix9729 = some suffix9730 := by decide +kernel

private theorem ok_root_10_3_4_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.l.l suffix9730 = some suffix9739 := by decide +kernel

private theorem ok_root_10_3_4_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.l.r suffix9739 = some suffix9770 := by decide +kernel

private theorem ok_root_10_3_4_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.l.l suffix9770 = some suffix9771 := by decide +kernel

private theorem ok_root_10_3_4_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.l.r suffix9771 = some suffix9804 := by decide +kernel

private theorem ok_root_10_3_4_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.l.l suffix9804 = some suffix9804 := by decide +kernel

private theorem ok_root_10_3_4_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.l.r suffix9804 = some suffix9805 := by decide +kernel

private theorem ok_root_10_3_4_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.l.l suffix9805 = some suffix9805 := by decide +kernel

private theorem ok_root_10_3_4_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.l.r suffix9805 = some suffix9806 := by decide +kernel

private theorem ok_root_10_3_4_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.l.l suffix9806 = some suffix9816 := by decide +kernel

private theorem ok_root_10_3_4_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.l.r suffix9816 = some suffix9848 := by decide +kernel

private theorem ok_root_10_3_4_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.l.l suffix9848 = some suffix9849 := by decide +kernel

private theorem ok_root_10_3_4_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.l.r suffix9849 = some suffix9882 := by decide +kernel

private theorem ok_root_10_3_4_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.l.l suffix9882 = some suffix9882 := by decide +kernel

private theorem ok_root_10_3_4_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.l.r suffix9882 = some suffix9883 := by decide +kernel

private theorem ok_root_10_3_4_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.l.l suffix9883 = some suffix9884 := by decide +kernel

private theorem ok_root_10_3_4_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.l.r suffix9884 = some suffix9885 := by decide +kernel

private theorem ok_root_10_3_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.r T4_3.l T5_4.l suffix9584 = some suffix9885 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_10.r T4_3.l T5_4.l suffix9585 = some suffix9885
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9730)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9653)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9586)
            · exact ok_root_10_3_4_b28_b0
            · exact ok_root_10_3_4_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9620)
            · exact ok_root_10_3_4_b28_b2
            · exact ok_root_10_3_4_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
            · exact ok_root_10_3_4_b28_b4
            · exact ok_root_10_3_4_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
            · exact ok_root_10_3_4_b28_b6
            · exact ok_root_10_3_4_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9654)
            · exact ok_root_10_3_4_b28_b8
            · exact ok_root_10_3_4_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9697)
            · exact ok_root_10_3_4_b28_b10
            · exact ok_root_10_3_4_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9728)
            · exact ok_root_10_3_4_b28_b12
            · exact ok_root_10_3_4_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9729)
            · exact ok_root_10_3_4_b28_b14
            · exact ok_root_10_3_4_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9806)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9739)
            · exact ok_root_10_3_4_b28_b16
            · exact ok_root_10_3_4_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9771)
            · exact ok_root_10_3_4_b28_b18
            · exact ok_root_10_3_4_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9804)
            · exact ok_root_10_3_4_b28_b20
            · exact ok_root_10_3_4_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9805)
            · exact ok_root_10_3_4_b28_b22
            · exact ok_root_10_3_4_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9882)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
            · exact ok_root_10_3_4_b28_b24
            · exact ok_root_10_3_4_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9849)
            · exact ok_root_10_3_4_b28_b26
            · exact ok_root_10_3_4_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9882)
            · exact ok_root_10_3_4_b28_b28
            · exact ok_root_10_3_4_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9884)
            · exact ok_root_10_3_4_b28_b30
            · exact ok_root_10_3_4_b28_b31

private theorem ok_root_10_3_4_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.l suffix9886 = some suffix9919 := by decide +kernel

private theorem ok_root_10_3_4_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.r suffix9919 = some suffix9951 := by decide +kernel

private theorem ok_root_10_3_4_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.l suffix9951 = some suffix9984 := by decide +kernel

private theorem ok_root_10_3_4_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.r suffix9984 = some suffix10017 := by decide +kernel

private theorem ok_root_10_3_4_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.l suffix10017 = some suffix10018 := by decide +kernel

private theorem ok_root_10_3_4_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.r suffix10018 = some suffix10019 := by decide +kernel

private theorem ok_root_10_3_4_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.l suffix10019 = some suffix10020 := by decide +kernel

private theorem ok_root_10_3_4_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.r suffix10020 = some suffix10021 := by decide +kernel

private theorem ok_root_10_3_4_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.l suffix10021 = some suffix10050 := by decide +kernel

private theorem ok_root_10_3_4_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.r suffix10050 = some suffix10066 := by decide +kernel

private theorem ok_root_10_3_4_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.l suffix10066 = some suffix10099 := by decide +kernel

private theorem ok_root_10_3_4_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.r suffix10099 = some suffix10127 := by decide +kernel

private theorem ok_root_10_3_4_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.l suffix10127 = some suffix10128 := by decide +kernel

private theorem ok_root_10_3_4_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.r suffix10128 = some suffix10129 := by decide +kernel

private theorem ok_root_10_3_4_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.l suffix10129 = some suffix10130 := by decide +kernel

private theorem ok_root_10_3_4_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.r suffix10130 = some suffix10131 := by decide +kernel

private theorem ok_root_10_3_4_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.l suffix10131 = some suffix10164 := by decide +kernel

private theorem ok_root_10_3_4_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.r suffix10164 = some suffix10197 := by decide +kernel

private theorem ok_root_10_3_4_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.l suffix10197 = some suffix10230 := by decide +kernel

private theorem ok_root_10_3_4_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.r suffix10230 = some suffix10263 := by decide +kernel

private theorem ok_root_10_3_4_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.l suffix10263 = some suffix10264 := by decide +kernel

private theorem ok_root_10_3_4_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.r suffix10264 = some suffix10265 := by decide +kernel

private theorem ok_root_10_3_4_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.l suffix10265 = some suffix10266 := by decide +kernel

private theorem ok_root_10_3_4_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.r suffix10266 = some suffix10267 := by decide +kernel

private theorem ok_root_10_3_4_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.l suffix10267 = some suffix10300 := by decide +kernel

private theorem ok_root_10_3_4_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.r suffix10300 = some suffix10330 := by decide +kernel

private theorem ok_root_10_3_4_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.l suffix10330 = some suffix10363 := by decide +kernel

private theorem ok_root_10_3_4_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.r suffix10363 = some suffix10396 := by decide +kernel

private theorem ok_root_10_3_4_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.l suffix10396 = some suffix10397 := by decide +kernel

private theorem ok_root_10_3_4_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.r suffix10397 = some suffix10398 := by decide +kernel

private theorem ok_root_10_3_4_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.l suffix10398 = some suffix10399 := by decide +kernel

private theorem ok_root_10_3_4_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.r suffix10399 = some suffix10400 := by decide +kernel

private theorem ok_root_10_3_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.r T4_3.l T5_4.r suffix9885 = some suffix10400 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_10.r T4_3.l T5_4.r suffix9886 = some suffix10400
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10131)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10021)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10017)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9919)
            · exact ok_root_10_3_4_b29_b0
            · exact ok_root_10_3_4_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9984)
            · exact ok_root_10_3_4_b29_b2
            · exact ok_root_10_3_4_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10018)
            · exact ok_root_10_3_4_b29_b4
            · exact ok_root_10_3_4_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10020)
            · exact ok_root_10_3_4_b29_b6
            · exact ok_root_10_3_4_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10127)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10050)
            · exact ok_root_10_3_4_b29_b8
            · exact ok_root_10_3_4_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10099)
            · exact ok_root_10_3_4_b29_b10
            · exact ok_root_10_3_4_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10128)
            · exact ok_root_10_3_4_b29_b12
            · exact ok_root_10_3_4_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10130)
            · exact ok_root_10_3_4_b29_b14
            · exact ok_root_10_3_4_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10267)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10164)
            · exact ok_root_10_3_4_b29_b16
            · exact ok_root_10_3_4_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10230)
            · exact ok_root_10_3_4_b29_b18
            · exact ok_root_10_3_4_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10264)
            · exact ok_root_10_3_4_b29_b20
            · exact ok_root_10_3_4_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10266)
            · exact ok_root_10_3_4_b29_b22
            · exact ok_root_10_3_4_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10300)
            · exact ok_root_10_3_4_b29_b24
            · exact ok_root_10_3_4_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10363)
            · exact ok_root_10_3_4_b29_b26
            · exact ok_root_10_3_4_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10397)
            · exact ok_root_10_3_4_b29_b28
            · exact ok_root_10_3_4_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10399)
            · exact ok_root_10_3_4_b29_b30
            · exact ok_root_10_3_4_b29_b31

private theorem ok_root_10_3_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.r T4_3.r T5_4.l suffix10400 = some suffix10472 := by decide +kernel

private theorem ok_root_10_3_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_1.r T3_10.r T4_3.r T5_4.r suffix10472 = some suffix10629 := by decide +kernel

private theorem ok_root_10_3_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_10.v).add T4_3.v).add T5_4.v) T1_10 T2_1 T3_10 T4_3 T5_4 suffix4492 = some suffix10629 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_1 T3_10 T4_3 T5_4 suffix4493 = some suffix10629
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4954)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4714)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4594)
            · exact ok_root_10_3_4_b0
            · exact ok_root_10_3_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4697)
            · exact ok_root_10_3_4_b2
            · exact ok_root_10_3_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4703)
            · exact ok_root_10_3_4_b4
            · exact ok_root_10_3_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
            · exact ok_root_10_3_4_b6
            · exact ok_root_10_3_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4858)
            · exact ok_root_10_3_4_b8
            · exact ok_root_10_3_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4932)
            · exact ok_root_10_3_4_b10
            · exact ok_root_10_3_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4942)
            · exact ok_root_10_3_4_b12
            · exact ok_root_10_3_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4953)
            · exact ok_root_10_3_4_b14
            · exact ok_root_10_3_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7272)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5540)
            · exact ok_root_10_3_4_b16
            · exact ok_root_10_3_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6490)
            · exact ok_root_10_3_4_b18
            · exact ok_root_10_3_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6760)
            · exact ok_root_10_3_4_b20
            · exact ok_root_10_3_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7191)
            · exact ok_root_10_3_4_b22
            · exact ok_root_10_3_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9584)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8190)
            · exact ok_root_10_3_4_b24
            · exact ok_root_10_3_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9309)
            · exact ok_root_10_3_4_b26
            · exact ok_root_10_3_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9885)
            · exact ok_root_10_3_4_b28
            · exact ok_root_10_3_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10472)
            · exact ok_root_10_3_4_b30
            · exact ok_root_10_3_4_b31

private theorem ok_root_10_3_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_10.l T2_1.l T3_10.l T4_3.l T5_5.l suffix10630 = some suffix10632 := by decide +kernel

private theorem ok_root_10_3_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_10.l T2_1.l T3_10.l T4_3.l T5_5.r suffix10632 = some suffix10632 := by decide +kernel

private theorem ok_root_10_3_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_10.l T2_1.l T3_10.l T4_3.r T5_5.l suffix10632 = some suffix10633 := by decide +kernel

private theorem ok_root_10_3_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_10.l T2_1.l T3_10.l T4_3.r T5_5.r suffix10633 = some suffix10633 := by decide +kernel

private theorem ok_root_10_3_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_10.l T2_1.l T3_10.r T4_3.l T5_5.l suffix10633 = some suffix10634 := by decide +kernel

private theorem ok_root_10_3_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_10.l T2_1.l T3_10.r T4_3.l T5_5.r suffix10634 = some suffix10634 := by decide +kernel

private theorem ok_root_10_3_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_10.l T2_1.l T3_10.r T4_3.r T5_5.l suffix10634 = some suffix10635 := by decide +kernel

private theorem ok_root_10_3_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_10.l T2_1.l T3_10.r T4_3.r T5_5.r suffix10635 = some suffix10635 := by decide +kernel

private theorem ok_root_10_3_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_10.l T2_1.r T3_10.l T4_3.l T5_5.l suffix10635 = some suffix10636 := by decide +kernel

private theorem ok_root_10_3_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_10.l T2_1.r T3_10.l T4_3.l T5_5.r suffix10636 = some suffix10636 := by decide +kernel

private theorem ok_root_10_3_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_10.l T2_1.r T3_10.l T4_3.r T5_5.l suffix10636 = some suffix10636 := by decide +kernel

private theorem ok_root_10_3_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_10.l T2_1.r T3_10.l T4_3.r T5_5.r suffix10636 = some suffix10636 := by decide +kernel

private theorem ok_root_10_3_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_10.l T2_1.r T3_10.r T4_3.l T5_5.l suffix10636 = some suffix10637 := by decide +kernel

private theorem ok_root_10_3_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_10.l T2_1.r T3_10.r T4_3.l T5_5.r suffix10637 = some suffix10637 := by decide +kernel

private theorem ok_root_10_3_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_10.l T2_1.r T3_10.r T4_3.r T5_5.l suffix10637 = some suffix10637 := by decide +kernel

private theorem ok_root_10_3_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_10.l T2_1.r T3_10.r T4_3.r T5_5.r suffix10637 = some suffix10637 := by decide +kernel

private theorem ok_root_10_3_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_10.r T2_1.l T3_10.l T4_3.l T5_5.l suffix10637 = some suffix10755 := by decide +kernel

private theorem ok_root_10_3_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_10.r T2_1.l T3_10.l T4_3.l T5_5.r suffix10755 = some suffix10756 := by decide +kernel

private theorem ok_root_10_3_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_10.r T2_1.l T3_10.l T4_3.r T5_5.l suffix10756 = some suffix10793 := by decide +kernel

private theorem ok_root_10_3_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_10.r T2_1.l T3_10.l T4_3.r T5_5.r suffix10793 = some suffix10794 := by decide +kernel

private theorem ok_root_10_3_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_10.r T2_1.l T3_10.r T4_3.l T5_5.l suffix10794 = some suffix10907 := by decide +kernel

private theorem ok_root_10_3_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_10.r T2_1.l T3_10.r T4_3.l T5_5.r suffix10907 = some suffix10908 := by decide +kernel

private theorem ok_root_10_3_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_10.r T2_1.l T3_10.r T4_3.r T5_5.l suffix10908 = some suffix10955 := by decide +kernel

private theorem ok_root_10_3_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_10.r T2_1.l T3_10.r T4_3.r T5_5.r suffix10955 = some suffix10956 := by decide +kernel

private theorem ok_root_10_3_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_10.r T2_1.r T3_10.l T4_3.l T5_5.l suffix10956 = some suffix11097 := by decide +kernel

private theorem ok_root_10_3_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_10.r T2_1.r T3_10.l T4_3.l T5_5.r suffix11097 = some suffix11098 := by decide +kernel

private theorem ok_root_10_3_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_10.r T2_1.r T3_10.l T4_3.r T5_5.l suffix11098 = some suffix11169 := by decide +kernel

private theorem ok_root_10_3_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_10.r T2_1.r T3_10.l T4_3.r T5_5.r suffix11169 = some suffix11170 := by decide +kernel

private theorem ok_root_10_3_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_10.r T2_1.r T3_10.r T4_3.l T5_5.l suffix11170 = some suffix11307 := by decide +kernel

private theorem ok_root_10_3_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_10.r T2_1.r T3_10.r T4_3.l T5_5.r suffix11307 = some suffix11308 := by decide +kernel

private theorem ok_root_10_3_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_10.r T2_1.r T3_10.r T4_3.r T5_5.l suffix11308 = some suffix11393 := by decide +kernel

private theorem ok_root_10_3_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_10.r T2_1.r T3_10.r T4_3.r T5_5.r suffix11393 = some suffix11394 := by decide +kernel

private theorem ok_root_10_3_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_10.v).add T4_3.v).add T5_5.v) T1_10 T2_1 T3_10 T4_3 T5_5 suffix10629 = some suffix11394 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_1 T3_10 T4_3 T5_5 suffix10630 = some suffix11394
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10637)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10635)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10633)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10632)
            · exact ok_root_10_3_5_b0
            · exact ok_root_10_3_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10633)
            · exact ok_root_10_3_5_b2
            · exact ok_root_10_3_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10634)
            · exact ok_root_10_3_5_b4
            · exact ok_root_10_3_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10635)
            · exact ok_root_10_3_5_b6
            · exact ok_root_10_3_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10636)
            · exact ok_root_10_3_5_b8
            · exact ok_root_10_3_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10636)
            · exact ok_root_10_3_5_b10
            · exact ok_root_10_3_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10637)
            · exact ok_root_10_3_5_b12
            · exact ok_root_10_3_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10637)
            · exact ok_root_10_3_5_b14
            · exact ok_root_10_3_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10956)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10794)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10755)
            · exact ok_root_10_3_5_b16
            · exact ok_root_10_3_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10793)
            · exact ok_root_10_3_5_b18
            · exact ok_root_10_3_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10907)
            · exact ok_root_10_3_5_b20
            · exact ok_root_10_3_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10955)
            · exact ok_root_10_3_5_b22
            · exact ok_root_10_3_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11170)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11097)
            · exact ok_root_10_3_5_b24
            · exact ok_root_10_3_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11169)
            · exact ok_root_10_3_5_b26
            · exact ok_root_10_3_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11307)
            · exact ok_root_10_3_5_b28
            · exact ok_root_10_3_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11393)
            · exact ok_root_10_3_5_b30
            · exact ok_root_10_3_5_b31

private theorem ok_root_10_3_6 : run_root_10_3 T5_6 suffix11394 = some suffix11395 := by decide +kernel

private theorem ok_root_10_3_7 : run_root_10_3 T5_7 suffix11395 = some suffix11395 := by decide +kernel

private theorem ok_root_10_3_8 : run_root_10_3 T5_8 suffix11395 = some suffix11395 := by decide +kernel

private theorem ok_root_10_3_9 : run_root_10_3 T5_9 suffix11395 = some suffix11395 := by decide +kernel

private theorem ok_root_10_3_10 : run_root_10_3 T5_10 suffix11395 = some suffix11395 := by decide +kernel

private theorem ok_root_10_3_11 : run_root_10_3 T5_11 suffix11395 = some suffix11395 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix4445 = some suffix11395 := by
  have h12 : allH [] run_root_10_3 suffix11395 = some suffix11395 := rfl
  have h11 := prepend (f := run_root_10_3) ok_root_10_3_11 h12
  have h10 := prepend (f := run_root_10_3) ok_root_10_3_10 h11
  have h9 := prepend (f := run_root_10_3) ok_root_10_3_9 h10
  have h8 := prepend (f := run_root_10_3) ok_root_10_3_8 h9
  have h7 := prepend (f := run_root_10_3) ok_root_10_3_7 h8
  have h6 := prepend (f := run_root_10_3) ok_root_10_3_6 h7
  have h5 := prepend (f := run_root_10_3) ok_root_10_3_5 h6
  have h4 := prepend (f := run_root_10_3) ok_root_10_3_4 h5
  have h3 := prepend (f := run_root_10_3) ok_root_10_3_3 h4
  have h2 := prepend (f := run_root_10_3) ok_root_10_3_2 h3
  have h1 := prepend (f := run_root_10_3) ok_root_10_3_1 h2
  have h0 := prepend (f := run_root_10_3) ok_root_10_3_0 h1
  exact h0

private theorem ok_root_10_4 : run_root_10 T4_4 suffix11395 = some suffix11407 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix11407 = some suffix11410 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix11410 = some suffix11413 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix11413 = some suffix11413 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix11413 = some suffix11413 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix11413 = some suffix11413 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix11413 = some suffix11414 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix11414 = some suffix11416 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix2179 = some suffix11416 := by
  have h12 : allH [] run_root_10 suffix11416 = some suffix11416 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix11416 = some suffix11447 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_1.v) T1_10 T2_1 L3 L4 L5 suffix0 = some suffix11447 := by
  have h12 : allH [] run_root suffix11447 = some suffix11447 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_1 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_01

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_10_1 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_1 L3 L4 L5 hs_10_1 = true := by
  rw [Replay10_01.original]
  exact Replay10_01.checked
#print axioms sub2_10_1
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_10_1 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
