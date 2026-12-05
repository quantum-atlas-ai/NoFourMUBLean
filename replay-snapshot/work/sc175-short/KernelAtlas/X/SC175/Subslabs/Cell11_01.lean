import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell11_01
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_1.v).add v.v) T1_11 T2_1 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix2 = some suffix3 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix3 = some suffix13 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix13 = some suffix147 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix147 = some suffix250 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix250 = some suffix268 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix268 = some suffix291 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix291 = some suffix330 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_1.v).add T3_8.v).add v.v) T1_11 T2_1 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix330 = some suffix330 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix330 = some suffix330 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix330 = some suffix331 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix331 = some suffix334 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix334 = some suffix334 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix334 = some suffix335 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix335 = some suffix337 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix337 = some suffix339 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix339 = some suffix347 := by decide +kernel

private noncomputable def run_root_8_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_8.v).add T4_9.v).add v.v) T1_11 T2_1 T3_8 T4_9 v

private theorem ok_root_8_9_0 : run_root_8_9 T5_0 suffix347 = some suffix347 := by decide +kernel

private theorem ok_root_8_9_1 : run_root_8_9 T5_1 suffix347 = some suffix347 := by decide +kernel

private theorem ok_root_8_9_2 : run_root_8_9 T5_2 suffix347 = some suffix348 := by decide +kernel

private theorem ok_root_8_9_3 : run_root_8_9 T5_3 suffix348 = some suffix349 := by decide +kernel

private theorem ok_root_8_9_4 : run_root_8_9 T5_4 suffix349 = some suffix350 := by decide +kernel

private theorem ok_root_8_9_5 : run_root_8_9 T5_5 suffix350 = some suffix415 := by decide +kernel

private theorem ok_root_8_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.l T3_8.l T4_9.l T5_6.l suffix416 = some suffix417 := by decide +kernel

private theorem ok_root_8_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.l T3_8.l T4_9.l T5_6.r suffix417 = some suffix417 := by decide +kernel

private theorem ok_root_8_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.l T3_8.l T4_9.r T5_6.l suffix417 = some suffix418 := by decide +kernel

private theorem ok_root_8_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.l T3_8.l T4_9.r T5_6.r suffix418 = some suffix419 := by decide +kernel

private theorem ok_root_8_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.l T3_8.r T4_9.l T5_6.l suffix419 = some suffix422 := by decide +kernel

private theorem ok_root_8_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.l T3_8.r T4_9.l T5_6.r suffix422 = some suffix422 := by decide +kernel

private theorem ok_root_8_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.l T3_8.r T4_9.r T5_6.l suffix422 = some suffix423 := by decide +kernel

private theorem ok_root_8_9_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.l T3_8.r T4_9.r T5_6.r suffix423 = some suffix424 := by decide +kernel

private theorem ok_root_8_9_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.r T3_8.l T4_9.l T5_6.l suffix424 = some suffix511 := by decide +kernel

private theorem ok_root_8_9_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.r T3_8.l T4_9.l T5_6.r suffix511 = some suffix545 := by decide +kernel

private theorem ok_root_8_9_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.r T3_8.l T4_9.r T5_6.l suffix545 = some suffix640 := by decide +kernel

private theorem ok_root_8_9_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.r T3_8.l T4_9.r T5_6.r suffix640 = some suffix711 := by decide +kernel

private theorem ok_root_8_9_6_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.l suffix712 = some suffix713 := by decide +kernel

private theorem ok_root_8_9_6_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.r suffix713 = some suffix714 := by decide +kernel

private theorem ok_root_8_9_6_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.l suffix714 = some suffix731 := by decide +kernel

private theorem ok_root_8_9_6_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.r suffix731 = some suffix756 := by decide +kernel

private theorem ok_root_8_9_6_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.l suffix756 = some suffix757 := by decide +kernel

private theorem ok_root_8_9_6_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.r suffix757 = some suffix758 := by decide +kernel

private theorem ok_root_8_9_6_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.l suffix758 = some suffix764 := by decide +kernel

private theorem ok_root_8_9_6_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.r suffix764 = some suffix778 := by decide +kernel

private theorem ok_root_8_9_6_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.l suffix778 = some suffix793 := by decide +kernel

private theorem ok_root_8_9_6_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.r suffix793 = some suffix818 := by decide +kernel

private theorem ok_root_8_9_6_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.l suffix818 = some suffix851 := by decide +kernel

private theorem ok_root_8_9_6_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.r suffix851 = some suffix884 := by decide +kernel

private theorem ok_root_8_9_6_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.l suffix884 = some suffix885 := by decide +kernel

private theorem ok_root_8_9_6_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.r suffix885 = some suffix901 := by decide +kernel

private theorem ok_root_8_9_6_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.l suffix901 = some suffix928 := by decide +kernel

private theorem ok_root_8_9_6_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.r suffix928 = some suffix961 := by decide +kernel

private theorem ok_root_8_9_6_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.l suffix961 = some suffix961 := by decide +kernel

private theorem ok_root_8_9_6_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.r suffix961 = some suffix961 := by decide +kernel

private theorem ok_root_8_9_6_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.l suffix961 = some suffix962 := by decide +kernel

private theorem ok_root_8_9_6_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.r suffix962 = some suffix963 := by decide +kernel

private theorem ok_root_8_9_6_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.l suffix963 = some suffix963 := by decide +kernel

private theorem ok_root_8_9_6_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.r suffix963 = some suffix963 := by decide +kernel

private theorem ok_root_8_9_6_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.l suffix963 = some suffix964 := by decide +kernel

private theorem ok_root_8_9_6_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.r suffix964 = some suffix965 := by decide +kernel

private theorem ok_root_8_9_6_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.l suffix965 = some suffix966 := by decide +kernel

private theorem ok_root_8_9_6_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.r suffix966 = some suffix967 := by decide +kernel

private theorem ok_root_8_9_6_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.l suffix967 = some suffix968 := by decide +kernel

private theorem ok_root_8_9_6_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.r suffix968 = some suffix995 := by decide +kernel

private theorem ok_root_8_9_6_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.l suffix995 = some suffix996 := by decide +kernel

private theorem ok_root_8_9_6_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.r suffix996 = some suffix997 := by decide +kernel

private theorem ok_root_8_9_6_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.l suffix997 = some suffix998 := by decide +kernel

private theorem ok_root_8_9_6_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.r suffix998 = some suffix1018 := by decide +kernel

private theorem ok_root_8_9_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.r T3_8.r T4_9.l T5_6.l suffix711 = some suffix1018 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.r T3_8.r T4_9.l T5_6.l suffix712 = some suffix1018
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
            · exact ok_root_8_9_6_b12_b0
            · exact ok_root_8_9_6_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix731)
            · exact ok_root_8_9_6_b12_b2
            · exact ok_root_8_9_6_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix757)
            · exact ok_root_8_9_6_b12_b4
            · exact ok_root_8_9_6_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix764)
            · exact ok_root_8_9_6_b12_b6
            · exact ok_root_8_9_6_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix884)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
            · exact ok_root_8_9_6_b12_b8
            · exact ok_root_8_9_6_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
            · exact ok_root_8_9_6_b12_b10
            · exact ok_root_8_9_6_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix885)
            · exact ok_root_8_9_6_b12_b12
            · exact ok_root_8_9_6_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix928)
            · exact ok_root_8_9_6_b12_b14
            · exact ok_root_8_9_6_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix965)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
            · exact ok_root_8_9_6_b12_b16
            · exact ok_root_8_9_6_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_8_9_6_b12_b18
            · exact ok_root_8_9_6_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
            · exact ok_root_8_9_6_b12_b20
            · exact ok_root_8_9_6_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
            · exact ok_root_8_9_6_b12_b22
            · exact ok_root_8_9_6_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix995)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
            · exact ok_root_8_9_6_b12_b24
            · exact ok_root_8_9_6_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix968)
            · exact ok_root_8_9_6_b12_b26
            · exact ok_root_8_9_6_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
            · exact ok_root_8_9_6_b12_b28
            · exact ok_root_8_9_6_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
            · exact ok_root_8_9_6_b12_b30
            · exact ok_root_8_9_6_b12_b31

private theorem ok_root_8_9_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.r T3_8.r T4_9.l T5_6.r suffix1018 = some suffix1144 := by decide +kernel

private theorem ok_root_8_9_6_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_6.l.l suffix1145 = some suffix1146 := by decide +kernel

private theorem ok_root_8_9_6_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_6.l.r suffix1146 = some suffix1147 := by decide +kernel

private theorem ok_root_8_9_6_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_6.l.l suffix1147 = some suffix1148 := by decide +kernel

private theorem ok_root_8_9_6_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_6.l.r suffix1148 = some suffix1149 := by decide +kernel

private theorem ok_root_8_9_6_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.l T5_6.l.l suffix1149 = some suffix1150 := by decide +kernel

private theorem ok_root_8_9_6_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.l T5_6.l.r suffix1150 = some suffix1151 := by decide +kernel

private theorem ok_root_8_9_6_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.r T5_6.l.l suffix1151 = some suffix1152 := by decide +kernel

private theorem ok_root_8_9_6_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.r T5_6.l.r suffix1152 = some suffix1153 := by decide +kernel

private theorem ok_root_8_9_6_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.r.l T5_6.l.l suffix1153 = some suffix1186 := by decide +kernel

private theorem ok_root_8_9_6_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.r.l T5_6.l.r suffix1186 = some suffix1219 := by decide +kernel

private theorem ok_root_8_9_6_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.r.r T5_6.l.l suffix1219 = some suffix1220 := by decide +kernel

private theorem ok_root_8_9_6_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.r.r T5_6.l.r suffix1220 = some suffix1253 := by decide +kernel

private theorem ok_root_8_9_6_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.r.l T5_6.l.l suffix1253 = some suffix1284 := by decide +kernel

private theorem ok_root_8_9_6_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.r.l T5_6.l.r suffix1284 = some suffix1317 := by decide +kernel

private theorem ok_root_8_9_6_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.r.r T5_6.l.l suffix1317 = some suffix1318 := by decide +kernel

private theorem ok_root_8_9_6_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.r.r T5_6.l.r suffix1318 = some suffix1349 := by decide +kernel

private theorem ok_root_8_9_6_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.r.l T5_6.l.l suffix1349 = some suffix1350 := by decide +kernel

private theorem ok_root_8_9_6_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.r.l T5_6.l.r suffix1350 = some suffix1351 := by decide +kernel

private theorem ok_root_8_9_6_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.r.r T5_6.l.l suffix1351 = some suffix1352 := by decide +kernel

private theorem ok_root_8_9_6_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.r.r T5_6.l.r suffix1352 = some suffix1353 := by decide +kernel

private theorem ok_root_8_9_6_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.r.l T5_6.l.l suffix1353 = some suffix1354 := by decide +kernel

private theorem ok_root_8_9_6_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.r.l T5_6.l.r suffix1354 = some suffix1355 := by decide +kernel

private theorem ok_root_8_9_6_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.r.r T5_6.l.l suffix1355 = some suffix1356 := by decide +kernel

private theorem ok_root_8_9_6_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.r.r T5_6.l.r suffix1356 = some suffix1357 := by decide +kernel

private theorem ok_root_8_9_6_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.r.l T5_6.l.l suffix1357 = some suffix1390 := by decide +kernel

private theorem ok_root_8_9_6_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.r.l T5_6.l.r suffix1390 = some suffix1423 := by decide +kernel

private theorem ok_root_8_9_6_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.r.r T5_6.l.l suffix1423 = some suffix1424 := by decide +kernel

private theorem ok_root_8_9_6_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.r.r T5_6.l.r suffix1424 = some suffix1457 := by decide +kernel

private theorem ok_root_8_9_6_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.r.l T5_6.l.l suffix1457 = some suffix1486 := by decide +kernel

private theorem ok_root_8_9_6_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.r.l T5_6.l.r suffix1486 = some suffix1519 := by decide +kernel

private theorem ok_root_8_9_6_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.r.r T5_6.l.l suffix1519 = some suffix1520 := by decide +kernel

private theorem ok_root_8_9_6_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.r.r T5_6.l.r suffix1520 = some suffix1553 := by decide +kernel

private theorem ok_root_8_9_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.r T3_8.r T4_9.r T5_6.l suffix1144 = some suffix1553 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.r T3_8.r T4_9.r T5_6.l suffix1145 = some suffix1553
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1349)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1153)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1149)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
            · exact ok_root_8_9_6_b14_b0
            · exact ok_root_8_9_6_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1148)
            · exact ok_root_8_9_6_b14_b2
            · exact ok_root_8_9_6_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
            · exact ok_root_8_9_6_b14_b4
            · exact ok_root_8_9_6_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
            · exact ok_root_8_9_6_b14_b6
            · exact ok_root_8_9_6_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1186)
            · exact ok_root_8_9_6_b14_b8
            · exact ok_root_8_9_6_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
            · exact ok_root_8_9_6_b14_b10
            · exact ok_root_8_9_6_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1284)
            · exact ok_root_8_9_6_b14_b12
            · exact ok_root_8_9_6_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1318)
            · exact ok_root_8_9_6_b14_b14
            · exact ok_root_8_9_6_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1353)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
            · exact ok_root_8_9_6_b14_b16
            · exact ok_root_8_9_6_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1352)
            · exact ok_root_8_9_6_b14_b18
            · exact ok_root_8_9_6_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
            · exact ok_root_8_9_6_b14_b20
            · exact ok_root_8_9_6_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1356)
            · exact ok_root_8_9_6_b14_b22
            · exact ok_root_8_9_6_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1457)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
            · exact ok_root_8_9_6_b14_b24
            · exact ok_root_8_9_6_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_8_9_6_b14_b26
            · exact ok_root_8_9_6_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
            · exact ok_root_8_9_6_b14_b28
            · exact ok_root_8_9_6_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
            · exact ok_root_8_9_6_b14_b30
            · exact ok_root_8_9_6_b14_b31

private theorem ok_root_8_9_6_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_6.r.l suffix1554 = some suffix1555 := by decide +kernel

private theorem ok_root_8_9_6_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_6.r.r suffix1555 = some suffix1556 := by decide +kernel

private theorem ok_root_8_9_6_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_6.r.l suffix1556 = some suffix1557 := by decide +kernel

private theorem ok_root_8_9_6_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_6.r.r suffix1557 = some suffix1557 := by decide +kernel

private theorem ok_root_8_9_6_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.l T5_6.r.l suffix1557 = some suffix1558 := by decide +kernel

private theorem ok_root_8_9_6_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.l T5_6.r.r suffix1558 = some suffix1559 := by decide +kernel

private theorem ok_root_8_9_6_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.r T5_6.r.l suffix1559 = some suffix1560 := by decide +kernel

private theorem ok_root_8_9_6_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.r T5_6.r.r suffix1560 = some suffix1560 := by decide +kernel

private theorem ok_root_8_9_6_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.r.l T5_6.r.l suffix1560 = some suffix1593 := by decide +kernel

private theorem ok_root_8_9_6_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.r.l T5_6.r.r suffix1593 = some suffix1594 := by decide +kernel

private theorem ok_root_8_9_6_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.r.r T5_6.r.l suffix1594 = some suffix1625 := by decide +kernel

private theorem ok_root_8_9_6_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.r.r T5_6.r.r suffix1625 = some suffix1626 := by decide +kernel

private theorem ok_root_8_9_6_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.r.l T5_6.r.l suffix1626 = some suffix1659 := by decide +kernel

private theorem ok_root_8_9_6_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.r.l T5_6.r.r suffix1659 = some suffix1660 := by decide +kernel

private theorem ok_root_8_9_6_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.r.r T5_6.r.l suffix1660 = some suffix1693 := by decide +kernel

private theorem ok_root_8_9_6_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.r.r T5_6.r.r suffix1693 = some suffix1694 := by decide +kernel

private theorem ok_root_8_9_6_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.r.l T5_6.r.l suffix1694 = some suffix1695 := by decide +kernel

private theorem ok_root_8_9_6_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.r.l T5_6.r.r suffix1695 = some suffix1695 := by decide +kernel

private theorem ok_root_8_9_6_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.r.r T5_6.r.l suffix1695 = some suffix1696 := by decide +kernel

private theorem ok_root_8_9_6_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.r.r T5_6.r.r suffix1696 = some suffix1696 := by decide +kernel

private theorem ok_root_8_9_6_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.r.l T5_6.r.l suffix1696 = some suffix1697 := by decide +kernel

private theorem ok_root_8_9_6_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.r.l T5_6.r.r suffix1697 = some suffix1697 := by decide +kernel

private theorem ok_root_8_9_6_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.r.r T5_6.r.l suffix1697 = some suffix1698 := by decide +kernel

private theorem ok_root_8_9_6_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.r.r T5_6.r.r suffix1698 = some suffix1698 := by decide +kernel

private theorem ok_root_8_9_6_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.r.l T5_6.r.l suffix1698 = some suffix1729 := by decide +kernel

private theorem ok_root_8_9_6_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.r.l T5_6.r.r suffix1729 = some suffix1730 := by decide +kernel

private theorem ok_root_8_9_6_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.r.r T5_6.r.l suffix1730 = some suffix1755 := by decide +kernel

private theorem ok_root_8_9_6_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.r.r T5_6.r.r suffix1755 = some suffix1756 := by decide +kernel

private theorem ok_root_8_9_6_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.r.l T5_6.r.l suffix1756 = some suffix1789 := by decide +kernel

private theorem ok_root_8_9_6_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.r.l T5_6.r.r suffix1789 = some suffix1790 := by decide +kernel

private theorem ok_root_8_9_6_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.r.r T5_6.r.l suffix1790 = some suffix1823 := by decide +kernel

private theorem ok_root_8_9_6_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.r.r T5_6.r.r suffix1823 = some suffix1824 := by decide +kernel

private theorem ok_root_8_9_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.r T3_8.r T4_9.r T5_6.r suffix1553 = some suffix1824 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.r T3_8.r T4_9.r T5_6.r suffix1554 = some suffix1824
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1560)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1557)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1555)
            · exact ok_root_8_9_6_b15_b0
            · exact ok_root_8_9_6_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1557)
            · exact ok_root_8_9_6_b15_b2
            · exact ok_root_8_9_6_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1558)
            · exact ok_root_8_9_6_b15_b4
            · exact ok_root_8_9_6_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1560)
            · exact ok_root_8_9_6_b15_b6
            · exact ok_root_8_9_6_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1593)
            · exact ok_root_8_9_6_b15_b8
            · exact ok_root_8_9_6_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
            · exact ok_root_8_9_6_b15_b10
            · exact ok_root_8_9_6_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
            · exact ok_root_8_9_6_b15_b12
            · exact ok_root_8_9_6_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1693)
            · exact ok_root_8_9_6_b15_b14
            · exact ok_root_8_9_6_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1695)
            · exact ok_root_8_9_6_b15_b16
            · exact ok_root_8_9_6_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1696)
            · exact ok_root_8_9_6_b15_b18
            · exact ok_root_8_9_6_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1697)
            · exact ok_root_8_9_6_b15_b20
            · exact ok_root_8_9_6_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
            · exact ok_root_8_9_6_b15_b22
            · exact ok_root_8_9_6_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
            · exact ok_root_8_9_6_b15_b24
            · exact ok_root_8_9_6_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
            · exact ok_root_8_9_6_b15_b26
            · exact ok_root_8_9_6_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1789)
            · exact ok_root_8_9_6_b15_b28
            · exact ok_root_8_9_6_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1823)
            · exact ok_root_8_9_6_b15_b30
            · exact ok_root_8_9_6_b15_b31

private theorem ok_root_8_9_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.l T3_8.l T4_9.l T5_6.l suffix1824 = some suffix1824 := by decide +kernel

private theorem ok_root_8_9_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.l T3_8.l T4_9.l T5_6.r suffix1824 = some suffix1824 := by decide +kernel

private theorem ok_root_8_9_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.l T3_8.l T4_9.r T5_6.l suffix1824 = some suffix1824 := by decide +kernel

private theorem ok_root_8_9_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.l T3_8.l T4_9.r T5_6.r suffix1824 = some suffix1824 := by decide +kernel

private theorem ok_root_8_9_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.l T3_8.r T4_9.l T5_6.l suffix1824 = some suffix1824 := by decide +kernel

private theorem ok_root_8_9_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.l T3_8.r T4_9.l T5_6.r suffix1824 = some suffix1824 := by decide +kernel

private theorem ok_root_8_9_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.l T3_8.r T4_9.r T5_6.l suffix1824 = some suffix1825 := by decide +kernel

private theorem ok_root_8_9_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.l T3_8.r T4_9.r T5_6.r suffix1825 = some suffix1825 := by decide +kernel

private theorem ok_root_8_9_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.r T3_8.l T4_9.l T5_6.l suffix1825 = some suffix1826 := by decide +kernel

private theorem ok_root_8_9_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.r T3_8.l T4_9.l T5_6.r suffix1826 = some suffix1826 := by decide +kernel

private theorem ok_root_8_9_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.r T3_8.l T4_9.r T5_6.l suffix1826 = some suffix1827 := by decide +kernel

private theorem ok_root_8_9_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.r T3_8.l T4_9.r T5_6.r suffix1827 = some suffix1828 := by decide +kernel

private theorem ok_root_8_9_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.r T3_8.r T4_9.l T5_6.l suffix1828 = some suffix1833 := by decide +kernel

private theorem ok_root_8_9_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.r T3_8.r T4_9.l T5_6.r suffix1833 = some suffix1834 := by decide +kernel

private theorem ok_root_8_9_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.r T3_8.r T4_9.r T5_6.l suffix1834 = some suffix1855 := by decide +kernel

private theorem ok_root_8_9_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.r T3_8.r T4_9.r T5_6.r suffix1855 = some suffix1867 := by decide +kernel

private theorem ok_root_8_9_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_8.v).add T4_9.v).add T5_6.v) T1_11 T2_1 T3_8 T4_9 T5_6 suffix415 = some suffix1867 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_1 T3_8 T4_9 T5_6 suffix416 = some suffix1867
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix424)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix419)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
            · exact ok_root_8_9_6_b0
            · exact ok_root_8_9_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
            · exact ok_root_8_9_6_b2
            · exact ok_root_8_9_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
            · exact ok_root_8_9_6_b4
            · exact ok_root_8_9_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
            · exact ok_root_8_9_6_b6
            · exact ok_root_8_9_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix711)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
            · exact ok_root_8_9_6_b8
            · exact ok_root_8_9_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_8_9_6_b10
            · exact ok_root_8_9_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
            · exact ok_root_8_9_6_b12
            · exact ok_root_8_9_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1553)
            · exact ok_root_8_9_6_b14
            · exact ok_root_8_9_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1825)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
            · exact ok_root_8_9_6_b16
            · exact ok_root_8_9_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
            · exact ok_root_8_9_6_b18
            · exact ok_root_8_9_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
            · exact ok_root_8_9_6_b20
            · exact ok_root_8_9_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1825)
            · exact ok_root_8_9_6_b22
            · exact ok_root_8_9_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
            · exact ok_root_8_9_6_b24
            · exact ok_root_8_9_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
            · exact ok_root_8_9_6_b26
            · exact ok_root_8_9_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1833)
            · exact ok_root_8_9_6_b28
            · exact ok_root_8_9_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1855)
            · exact ok_root_8_9_6_b30
            · exact ok_root_8_9_6_b31

private theorem ok_root_8_9_7 : run_root_8_9 T5_7 suffix1867 = some suffix1872 := by decide +kernel

private theorem ok_root_8_9_8 : run_root_8_9 T5_8 suffix1872 = some suffix1872 := by decide +kernel

private theorem ok_root_8_9_9 : run_root_8_9 T5_9 suffix1872 = some suffix1872 := by decide +kernel

private theorem ok_root_8_9_10 : run_root_8_9 T5_10 suffix1872 = some suffix1872 := by decide +kernel

private theorem ok_root_8_9_11 : run_root_8_9 T5_11 suffix1872 = some suffix1872 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix347 = some suffix1872 := by
  have h12 : allH [] run_root_8_9 suffix1872 = some suffix1872 := rfl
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

private theorem ok_root_8_10 : run_root_8 T4_10 suffix1872 = some suffix1912 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix1912 = some suffix1912 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix330 = some suffix1912 := by
  have h12 : allH [] run_root_8 suffix1912 = some suffix1912 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_1.v).add T3_9.v).add v.v) T1_11 T2_1 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix1912 = some suffix1912 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix1912 = some suffix1912 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix1912 = some suffix1919 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix1919 = some suffix2030 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix2030 = some suffix2039 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix2039 = some suffix2039 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix2039 = some suffix2040 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix2040 = some suffix2041 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix2041 = some suffix2043 := by decide +kernel

private noncomputable def run_root_9_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_9.v).add T4_9.v).add v.v) T1_11 T2_1 T3_9 T4_9 v

private theorem ok_root_9_9_0 : run_root_9_9 T5_0 suffix2043 = some suffix2043 := by decide +kernel

private theorem ok_root_9_9_1 : run_root_9_9 T5_1 suffix2043 = some suffix2043 := by decide +kernel

private theorem ok_root_9_9_2 : run_root_9_9 T5_2 suffix2043 = some suffix2043 := by decide +kernel

private theorem ok_root_9_9_3 : run_root_9_9 T5_3 suffix2043 = some suffix2043 := by decide +kernel

private theorem ok_root_9_9_4 : run_root_9_9 T5_4 suffix2043 = some suffix2043 := by decide +kernel

private theorem ok_root_9_9_5 : run_root_9_9 T5_5 suffix2043 = some suffix2047 := by decide +kernel

private theorem ok_root_9_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.l T3_9.l T4_9.l T5_6.l suffix2048 = some suffix2048 := by decide +kernel

private theorem ok_root_9_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.l T3_9.l T4_9.l T5_6.r suffix2048 = some suffix2048 := by decide +kernel

private theorem ok_root_9_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.l T3_9.l T4_9.r T5_6.l suffix2048 = some suffix2049 := by decide +kernel

private theorem ok_root_9_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.l T3_9.l T4_9.r T5_6.r suffix2049 = some suffix2049 := by decide +kernel

private theorem ok_root_9_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.l T3_9.r T4_9.l T5_6.l suffix2049 = some suffix2049 := by decide +kernel

private theorem ok_root_9_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.l T3_9.r T4_9.l T5_6.r suffix2049 = some suffix2049 := by decide +kernel

private theorem ok_root_9_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.l T3_9.r T4_9.r T5_6.l suffix2049 = some suffix2049 := by decide +kernel

private theorem ok_root_9_9_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.l T3_9.r T4_9.r T5_6.r suffix2049 = some suffix2049 := by decide +kernel

private theorem ok_root_9_9_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.r T3_9.l T4_9.l T5_6.l suffix2049 = some suffix2101 := by decide +kernel

private theorem ok_root_9_9_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.r T3_9.l T4_9.l T5_6.r suffix2101 = some suffix2151 := by decide +kernel

private theorem ok_root_9_9_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.r T3_9.l T4_9.r T5_6.l suffix2151 = some suffix2302 := by decide +kernel

private theorem ok_root_9_9_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.r T3_9.l T4_9.r T5_6.r suffix2302 = some suffix2468 := by decide +kernel

private theorem ok_root_9_9_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.r T3_9.r T4_9.l T5_6.l suffix2468 = some suffix2468 := by decide +kernel

private theorem ok_root_9_9_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.r T3_9.r T4_9.l T5_6.r suffix2468 = some suffix2469 := by decide +kernel

private theorem ok_root_9_9_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.r T3_9.r T4_9.r T5_6.l suffix2469 = some suffix2470 := by decide +kernel

private theorem ok_root_9_9_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.r T3_9.r T4_9.r T5_6.r suffix2470 = some suffix2474 := by decide +kernel

private theorem ok_root_9_9_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.l T3_9.l T4_9.l T5_6.l suffix2474 = some suffix2474 := by decide +kernel

private theorem ok_root_9_9_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.l T3_9.l T4_9.l T5_6.r suffix2474 = some suffix2474 := by decide +kernel

private theorem ok_root_9_9_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.l T3_9.l T4_9.r T5_6.l suffix2474 = some suffix2474 := by decide +kernel

private theorem ok_root_9_9_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.l T3_9.l T4_9.r T5_6.r suffix2474 = some suffix2474 := by decide +kernel

private theorem ok_root_9_9_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.l T3_9.r T4_9.l T5_6.l suffix2474 = some suffix2474 := by decide +kernel

private theorem ok_root_9_9_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.l T3_9.r T4_9.l T5_6.r suffix2474 = some suffix2474 := by decide +kernel

private theorem ok_root_9_9_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.l T3_9.r T4_9.r T5_6.l suffix2474 = some suffix2474 := by decide +kernel

private theorem ok_root_9_9_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.l T3_9.r T4_9.r T5_6.r suffix2474 = some suffix2474 := by decide +kernel

private theorem ok_root_9_9_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.r T3_9.l T4_9.l T5_6.l suffix2474 = some suffix2476 := by decide +kernel

private theorem ok_root_9_9_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.r T3_9.l T4_9.l T5_6.r suffix2476 = some suffix2478 := by decide +kernel

private theorem ok_root_9_9_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.r T3_9.l T4_9.r T5_6.l suffix2478 = some suffix2492 := by decide +kernel

private theorem ok_root_9_9_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.r T3_9.l T4_9.r T5_6.r suffix2492 = some suffix2507 := by decide +kernel

private theorem ok_root_9_9_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.r T3_9.r T4_9.l T5_6.l suffix2507 = some suffix2507 := by decide +kernel

private theorem ok_root_9_9_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.r T3_9.r T4_9.l T5_6.r suffix2507 = some suffix2507 := by decide +kernel

private theorem ok_root_9_9_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.r T3_9.r T4_9.r T5_6.l suffix2507 = some suffix2508 := by decide +kernel

private theorem ok_root_9_9_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.r T3_9.r T4_9.r T5_6.r suffix2508 = some suffix2511 := by decide +kernel

private theorem ok_root_9_9_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_9.v).add T4_9.v).add T5_6.v) T1_11 T2_1 T3_9 T4_9 T5_6 suffix2047 = some suffix2511 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_1 T3_9 T4_9 T5_6 suffix2048 = some suffix2511
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
            · exact ok_root_9_9_6_b0
            · exact ok_root_9_9_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_9_9_6_b2
            · exact ok_root_9_9_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_9_9_6_b4
            · exact ok_root_9_9_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_9_9_6_b6
            · exact ok_root_9_9_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2101)
            · exact ok_root_9_9_6_b8
            · exact ok_root_9_9_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2302)
            · exact ok_root_9_9_6_b10
            · exact ok_root_9_9_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2468)
            · exact ok_root_9_9_6_b12
            · exact ok_root_9_9_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2470)
            · exact ok_root_9_9_6_b14
            · exact ok_root_9_9_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_9_9_6_b16
            · exact ok_root_9_9_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_9_9_6_b18
            · exact ok_root_9_9_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_9_9_6_b20
            · exact ok_root_9_9_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_9_9_6_b22
            · exact ok_root_9_9_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
            · exact ok_root_9_9_6_b24
            · exact ok_root_9_9_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2492)
            · exact ok_root_9_9_6_b26
            · exact ok_root_9_9_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
            · exact ok_root_9_9_6_b28
            · exact ok_root_9_9_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
            · exact ok_root_9_9_6_b30
            · exact ok_root_9_9_6_b31

private theorem ok_root_9_9_7 : run_root_9_9 T5_7 suffix2511 = some suffix2516 := by decide +kernel

private theorem ok_root_9_9_8 : run_root_9_9 T5_8 suffix2516 = some suffix2516 := by decide +kernel

private theorem ok_root_9_9_9 : run_root_9_9 T5_9 suffix2516 = some suffix2516 := by decide +kernel

private theorem ok_root_9_9_10 : run_root_9_9 T5_10 suffix2516 = some suffix2516 := by decide +kernel

private theorem ok_root_9_9_11 : run_root_9_9 T5_11 suffix2516 = some suffix2516 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix2043 = some suffix2516 := by
  have h12 : allH [] run_root_9_9 suffix2516 = some suffix2516 := rfl
  have h11 := prepend (f := run_root_9_9) ok_root_9_9_11 h12
  have h10 := prepend (f := run_root_9_9) ok_root_9_9_10 h11
  have h9 := prepend (f := run_root_9_9) ok_root_9_9_9 h10
  have h8 := prepend (f := run_root_9_9) ok_root_9_9_8 h9
  have h7 := prepend (f := run_root_9_9) ok_root_9_9_7 h8
  have h6 := prepend (f := run_root_9_9) ok_root_9_9_6 h7
  have h5 := prepend (f := run_root_9_9) ok_root_9_9_5 h6
  have h4 := prepend (f := run_root_9_9) ok_root_9_9_4 h5
  have h3 := prepend (f := run_root_9_9) ok_root_9_9_3 h4
  have h2 := prepend (f := run_root_9_9) ok_root_9_9_2 h3
  have h1 := prepend (f := run_root_9_9) ok_root_9_9_1 h2
  have h0 := prepend (f := run_root_9_9) ok_root_9_9_0 h1
  exact h0

private theorem ok_root_9_10 : run_root_9 T4_10 suffix2516 = some suffix2554 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix2554 = some suffix2555 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix1912 = some suffix2555 := by
  have h12 : allH [] run_root_9 suffix2555 = some suffix2555 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_1.v).add T3_10.v).add v.v) T1_11 T2_1 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix2555 = some suffix2556 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix2556 = some suffix2558 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix2558 = some suffix2609 := by decide +kernel

private noncomputable def run_root_10_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_10.v).add T4_3.v).add v.v) T1_11 T2_1 T3_10 T4_3 v

private theorem ok_root_10_3_0 : run_root_10_3 T5_0 suffix2609 = some suffix2609 := by decide +kernel

private theorem ok_root_10_3_1 : run_root_10_3 T5_1 suffix2609 = some suffix2609 := by decide +kernel

private theorem ok_root_10_3_2 : run_root_10_3 T5_2 suffix2609 = some suffix2609 := by decide +kernel

private theorem ok_root_10_3_3 : run_root_10_3 T5_3 suffix2609 = some suffix2618 := by decide +kernel

private theorem ok_root_10_3_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_11.l T2_1.l T3_10.l T4_3.l T5_4.l suffix2619 = some suffix2722 := by decide +kernel

private theorem ok_root_10_3_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.l suffix2723 = some suffix2724 := by decide +kernel

private theorem ok_root_10_3_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.r suffix2724 = some suffix2725 := by decide +kernel

private theorem ok_root_10_3_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.l suffix2725 = some suffix2738 := by decide +kernel

private theorem ok_root_10_3_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.r suffix2738 = some suffix2748 := by decide +kernel

private theorem ok_root_10_3_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.l suffix2748 = some suffix2763 := by decide +kernel

private theorem ok_root_10_3_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.r suffix2763 = some suffix2770 := by decide +kernel

private theorem ok_root_10_3_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.l.r T5_4.r.l suffix2770 = some suffix2791 := by decide +kernel

private theorem ok_root_10_3_4_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.l.r T5_4.r.r suffix2791 = some suffix2815 := by decide +kernel

private theorem ok_root_10_3_4_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.r T3_10.l.l T4_3.l.l T5_4.r.l suffix2815 = some suffix2816 := by decide +kernel

private theorem ok_root_10_3_4_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.r T3_10.l.l T4_3.l.l T5_4.r.r suffix2816 = some suffix2817 := by decide +kernel

private theorem ok_root_10_3_4_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.r T3_10.l.l T4_3.l.r T5_4.r.l suffix2817 = some suffix2850 := by decide +kernel

private theorem ok_root_10_3_4_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.r T3_10.l.l T4_3.l.r T5_4.r.r suffix2850 = some suffix2882 := by decide +kernel

private theorem ok_root_10_3_4_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.r T3_10.l.r T4_3.l.l T5_4.r.l suffix2882 = some suffix2915 := by decide +kernel

private theorem ok_root_10_3_4_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.r T3_10.l.r T4_3.l.l T5_4.r.r suffix2915 = some suffix2942 := by decide +kernel

private theorem ok_root_10_3_4_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.r T3_10.l.r T4_3.l.r T5_4.r.l suffix2942 = some suffix2975 := by decide +kernel

private theorem ok_root_10_3_4_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.r T3_10.l.r T4_3.l.r T5_4.r.r suffix2975 = some suffix3008 := by decide +kernel

private theorem ok_root_10_3_4_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.l suffix3008 = some suffix3009 := by decide +kernel

private theorem ok_root_10_3_4_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.r suffix3009 = some suffix3009 := by decide +kernel

private theorem ok_root_10_3_4_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.l suffix3009 = some suffix3010 := by decide +kernel

private theorem ok_root_10_3_4_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.r suffix3010 = some suffix3011 := by decide +kernel

private theorem ok_root_10_3_4_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.l suffix3011 = some suffix3012 := by decide +kernel

private theorem ok_root_10_3_4_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.r suffix3012 = some suffix3013 := by decide +kernel

private theorem ok_root_10_3_4_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.l T3_10.l.r T4_3.l.r T5_4.r.l suffix3013 = some suffix3014 := by decide +kernel

private theorem ok_root_10_3_4_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.l T3_10.l.r T4_3.l.r T5_4.r.r suffix3014 = some suffix3015 := by decide +kernel

private theorem ok_root_10_3_4_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.r T3_10.l.l T4_3.l.l T5_4.r.l suffix3015 = some suffix3016 := by decide +kernel

private theorem ok_root_10_3_4_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.r T3_10.l.l T4_3.l.l T5_4.r.r suffix3016 = some suffix3017 := by decide +kernel

private theorem ok_root_10_3_4_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.r T3_10.l.l T4_3.l.r T5_4.r.l suffix3017 = some suffix3018 := by decide +kernel

private theorem ok_root_10_3_4_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.r T3_10.l.l T4_3.l.r T5_4.r.r suffix3018 = some suffix3019 := by decide +kernel

private theorem ok_root_10_3_4_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.r T3_10.l.r T4_3.l.l T5_4.r.l suffix3019 = some suffix3020 := by decide +kernel

private theorem ok_root_10_3_4_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.r T3_10.l.r T4_3.l.l T5_4.r.r suffix3020 = some suffix3021 := by decide +kernel

private theorem ok_root_10_3_4_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.r T3_10.l.r T4_3.l.r T5_4.r.l suffix3021 = some suffix3044 := by decide +kernel

private theorem ok_root_10_3_4_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.r T3_10.l.r T4_3.l.r T5_4.r.r suffix3044 = some suffix3073 := by decide +kernel

private theorem ok_root_10_3_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_11.l T2_1.l T3_10.l T4_3.l T5_4.r suffix2722 = some suffix3073 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.l T3_10.l T4_3.l T5_4.r suffix2723 = some suffix3073
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3008)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2815)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2748)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
            · exact ok_root_10_3_4_b1_b0
            · exact ok_root_10_3_4_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
            · exact ok_root_10_3_4_b1_b2
            · exact ok_root_10_3_4_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
            · exact ok_root_10_3_4_b1_b4
            · exact ok_root_10_3_4_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2791)
            · exact ok_root_10_3_4_b1_b6
            · exact ok_root_10_3_4_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2882)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2816)
            · exact ok_root_10_3_4_b1_b8
            · exact ok_root_10_3_4_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
            · exact ok_root_10_3_4_b1_b10
            · exact ok_root_10_3_4_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2915)
            · exact ok_root_10_3_4_b1_b12
            · exact ok_root_10_3_4_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2975)
            · exact ok_root_10_3_4_b1_b14
            · exact ok_root_10_3_4_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3015)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3009)
            · exact ok_root_10_3_4_b1_b16
            · exact ok_root_10_3_4_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
            · exact ok_root_10_3_4_b1_b18
            · exact ok_root_10_3_4_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
            · exact ok_root_10_3_4_b1_b20
            · exact ok_root_10_3_4_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3014)
            · exact ok_root_10_3_4_b1_b22
            · exact ok_root_10_3_4_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
            · exact ok_root_10_3_4_b1_b24
            · exact ok_root_10_3_4_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3018)
            · exact ok_root_10_3_4_b1_b26
            · exact ok_root_10_3_4_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
            · exact ok_root_10_3_4_b1_b28
            · exact ok_root_10_3_4_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3044)
            · exact ok_root_10_3_4_b1_b30
            · exact ok_root_10_3_4_b1_b31

private theorem ok_root_10_3_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_11.l T2_1.l T3_10.l T4_3.r T5_4.l suffix3073 = some suffix3108 := by decide +kernel

private theorem ok_root_10_3_4_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.r.l T5_4.r.l suffix3109 = some suffix3110 := by decide +kernel

private theorem ok_root_10_3_4_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.r.l T5_4.r.r suffix3110 = some suffix3113 := by decide +kernel

private theorem ok_root_10_3_4_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.r.r T5_4.r.l suffix3113 = some suffix3113 := by decide +kernel

private theorem ok_root_10_3_4_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.r.r T5_4.r.r suffix3113 = some suffix3113 := by decide +kernel

private theorem ok_root_10_3_4_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.r.l T5_4.r.l suffix3113 = some suffix3120 := by decide +kernel

private theorem ok_root_10_3_4_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.r.l T5_4.r.r suffix3120 = some suffix3131 := by decide +kernel

private theorem ok_root_10_3_4_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.r.r T5_4.r.l suffix3131 = some suffix3131 := by decide +kernel

private theorem ok_root_10_3_4_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.r.r T5_4.r.r suffix3131 = some suffix3132 := by decide +kernel

private theorem ok_root_10_3_4_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.r T3_10.l.l T4_3.r.l T5_4.r.l suffix3132 = some suffix3152 := by decide +kernel

private theorem ok_root_10_3_4_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.r T3_10.l.l T4_3.r.l T5_4.r.r suffix3152 = some suffix3180 := by decide +kernel

private theorem ok_root_10_3_4_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.r T3_10.l.l T4_3.r.r T5_4.r.l suffix3180 = some suffix3182 := by decide +kernel

private theorem ok_root_10_3_4_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.r T3_10.l.l T4_3.r.r T5_4.r.r suffix3182 = some suffix3183 := by decide +kernel

private theorem ok_root_10_3_4_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.r T3_10.l.r T4_3.r.l T5_4.r.l suffix3183 = some suffix3216 := by decide +kernel

private theorem ok_root_10_3_4_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.r T3_10.l.r T4_3.r.l T5_4.r.r suffix3216 = some suffix3249 := by decide +kernel

private theorem ok_root_10_3_4_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.r T3_10.l.r T4_3.r.r T5_4.r.l suffix3249 = some suffix3258 := by decide +kernel

private theorem ok_root_10_3_4_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.r T3_10.l.r T4_3.r.r T5_4.r.r suffix3258 = some suffix3274 := by decide +kernel

private theorem ok_root_10_3_4_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.l T3_10.l.l T4_3.r.l T5_4.r.l suffix3274 = some suffix3274 := by decide +kernel

private theorem ok_root_10_3_4_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.l T3_10.l.l T4_3.r.l T5_4.r.r suffix3274 = some suffix3275 := by decide +kernel

private theorem ok_root_10_3_4_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.l T3_10.l.l T4_3.r.r T5_4.r.l suffix3275 = some suffix3275 := by decide +kernel

private theorem ok_root_10_3_4_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.l T3_10.l.l T4_3.r.r T5_4.r.r suffix3275 = some suffix3275 := by decide +kernel

private theorem ok_root_10_3_4_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.l T3_10.l.r T4_3.r.l T5_4.r.l suffix3275 = some suffix3276 := by decide +kernel

private theorem ok_root_10_3_4_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.l T3_10.l.r T4_3.r.l T5_4.r.r suffix3276 = some suffix3277 := by decide +kernel

private theorem ok_root_10_3_4_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.l T3_10.l.r T4_3.r.r T5_4.r.l suffix3277 = some suffix3277 := by decide +kernel

private theorem ok_root_10_3_4_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.l T3_10.l.r T4_3.r.r T5_4.r.r suffix3277 = some suffix3277 := by decide +kernel

private theorem ok_root_10_3_4_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.r T3_10.l.l T4_3.r.l T5_4.r.l suffix3277 = some suffix3285 := by decide +kernel

private theorem ok_root_10_3_4_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.r T3_10.l.l T4_3.r.l T5_4.r.r suffix3285 = some suffix3299 := by decide +kernel

private theorem ok_root_10_3_4_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.r T3_10.l.l T4_3.r.r T5_4.r.l suffix3299 = some suffix3300 := by decide +kernel

private theorem ok_root_10_3_4_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.r T3_10.l.l T4_3.r.r T5_4.r.r suffix3300 = some suffix3301 := by decide +kernel

private theorem ok_root_10_3_4_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.r T3_10.l.r T4_3.r.l T5_4.r.l suffix3301 = some suffix3322 := by decide +kernel

private theorem ok_root_10_3_4_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.r T3_10.l.r T4_3.r.l T5_4.r.r suffix3322 = some suffix3352 := by decide +kernel

private theorem ok_root_10_3_4_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.l.r T3_10.l.r T4_3.r.r T5_4.r.l suffix3352 = some suffix3355 := by decide +kernel

private theorem ok_root_10_3_4_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.l.r T3_10.l.r T4_3.r.r T5_4.r.r suffix3355 = some suffix3366 := by decide +kernel

private theorem ok_root_10_3_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_11.l T2_1.l T3_10.l T4_3.r T5_4.r suffix3108 = some suffix3366 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.l T3_10.l T4_3.r T5_4.r suffix3109 = some suffix3366
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3132)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3113)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3110)
            · exact ok_root_10_3_4_b3_b0
            · exact ok_root_10_3_4_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3113)
            · exact ok_root_10_3_4_b3_b2
            · exact ok_root_10_3_4_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3120)
            · exact ok_root_10_3_4_b3_b4
            · exact ok_root_10_3_4_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
            · exact ok_root_10_3_4_b3_b6
            · exact ok_root_10_3_4_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3152)
            · exact ok_root_10_3_4_b3_b8
            · exact ok_root_10_3_4_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3182)
            · exact ok_root_10_3_4_b3_b10
            · exact ok_root_10_3_4_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
            · exact ok_root_10_3_4_b3_b12
            · exact ok_root_10_3_4_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3258)
            · exact ok_root_10_3_4_b3_b14
            · exact ok_root_10_3_4_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
            · exact ok_root_10_3_4_b3_b16
            · exact ok_root_10_3_4_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3275)
            · exact ok_root_10_3_4_b3_b18
            · exact ok_root_10_3_4_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3276)
            · exact ok_root_10_3_4_b3_b20
            · exact ok_root_10_3_4_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
            · exact ok_root_10_3_4_b3_b22
            · exact ok_root_10_3_4_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
            · exact ok_root_10_3_4_b3_b24
            · exact ok_root_10_3_4_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3300)
            · exact ok_root_10_3_4_b3_b26
            · exact ok_root_10_3_4_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_10_3_4_b3_b28
            · exact ok_root_10_3_4_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3355)
            · exact ok_root_10_3_4_b3_b30
            · exact ok_root_10_3_4_b3_b31

private theorem ok_root_10_3_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_11.l T2_1.l T3_10.r T4_3.l T5_4.l suffix3366 = some suffix3381 := by decide +kernel

private theorem ok_root_10_3_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_11.l T2_1.l T3_10.r T4_3.l T5_4.r suffix3381 = some suffix3530 := by decide +kernel

private theorem ok_root_10_3_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_11.l T2_1.l T3_10.r T4_3.r T5_4.l suffix3530 = some suffix3539 := by decide +kernel

private theorem ok_root_10_3_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_11.l T2_1.l T3_10.r T4_3.r T5_4.r suffix3539 = some suffix3678 := by decide +kernel

private theorem ok_root_10_3_4_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.l suffix3679 = some suffix3680 := by decide +kernel

private theorem ok_root_10_3_4_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.r suffix3680 = some suffix3681 := by decide +kernel

private theorem ok_root_10_3_4_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.l suffix3681 = some suffix3682 := by decide +kernel

private theorem ok_root_10_3_4_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.r suffix3682 = some suffix3715 := by decide +kernel

private theorem ok_root_10_3_4_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.l suffix3715 = some suffix3716 := by decide +kernel

private theorem ok_root_10_3_4_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.r suffix3716 = some suffix3747 := by decide +kernel

private theorem ok_root_10_3_4_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.l suffix3747 = some suffix3764 := by decide +kernel

private theorem ok_root_10_3_4_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.r suffix3764 = some suffix3797 := by decide +kernel

private theorem ok_root_10_3_4_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.l suffix3797 = some suffix3798 := by decide +kernel

private theorem ok_root_10_3_4_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.r suffix3798 = some suffix3799 := by decide +kernel

private theorem ok_root_10_3_4_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.l suffix3799 = some suffix3800 := by decide +kernel

private theorem ok_root_10_3_4_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.r suffix3800 = some suffix3832 := by decide +kernel

private theorem ok_root_10_3_4_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.l suffix3832 = some suffix3833 := by decide +kernel

private theorem ok_root_10_3_4_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.r suffix3833 = some suffix3860 := by decide +kernel

private theorem ok_root_10_3_4_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.l suffix3860 = some suffix3881 := by decide +kernel

private theorem ok_root_10_3_4_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.r suffix3881 = some suffix3914 := by decide +kernel

private theorem ok_root_10_3_4_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.l suffix3914 = some suffix3914 := by decide +kernel

private theorem ok_root_10_3_4_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.r suffix3914 = some suffix3915 := by decide +kernel

private theorem ok_root_10_3_4_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.l suffix3915 = some suffix3916 := by decide +kernel

private theorem ok_root_10_3_4_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.r suffix3916 = some suffix3917 := by decide +kernel

private theorem ok_root_10_3_4_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.l suffix3917 = some suffix3917 := by decide +kernel

private theorem ok_root_10_3_4_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.r suffix3917 = some suffix3918 := by decide +kernel

private theorem ok_root_10_3_4_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.l suffix3918 = some suffix3919 := by decide +kernel

private theorem ok_root_10_3_4_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.r suffix3919 = some suffix3938 := by decide +kernel

private theorem ok_root_10_3_4_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.l suffix3938 = some suffix3938 := by decide +kernel

private theorem ok_root_10_3_4_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.r suffix3938 = some suffix3939 := by decide +kernel

private theorem ok_root_10_3_4_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.l suffix3939 = some suffix3940 := by decide +kernel

private theorem ok_root_10_3_4_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.r suffix3940 = some suffix3941 := by decide +kernel

private theorem ok_root_10_3_4_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.l suffix3941 = some suffix3941 := by decide +kernel

private theorem ok_root_10_3_4_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.r suffix3941 = some suffix3942 := by decide +kernel

private theorem ok_root_10_3_4_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.l suffix3942 = some suffix3943 := by decide +kernel

private theorem ok_root_10_3_4_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.r suffix3943 = some suffix3963 := by decide +kernel

private theorem ok_root_10_3_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_11.l T2_1.r T3_10.l T4_3.l T5_4.l suffix3678 = some suffix3963 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.r T3_10.l T4_3.l T5_4.l suffix3679 = some suffix3963
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3914)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3797)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3680)
            · exact ok_root_10_3_4_b8_b0
            · exact ok_root_10_3_4_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
            · exact ok_root_10_3_4_b8_b2
            · exact ok_root_10_3_4_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3716)
            · exact ok_root_10_3_4_b8_b4
            · exact ok_root_10_3_4_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3764)
            · exact ok_root_10_3_4_b8_b6
            · exact ok_root_10_3_4_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3798)
            · exact ok_root_10_3_4_b8_b8
            · exact ok_root_10_3_4_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
            · exact ok_root_10_3_4_b8_b10
            · exact ok_root_10_3_4_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3833)
            · exact ok_root_10_3_4_b8_b12
            · exact ok_root_10_3_4_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3881)
            · exact ok_root_10_3_4_b8_b14
            · exact ok_root_10_3_4_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3914)
            · exact ok_root_10_3_4_b8_b16
            · exact ok_root_10_3_4_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3916)
            · exact ok_root_10_3_4_b8_b18
            · exact ok_root_10_3_4_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3917)
            · exact ok_root_10_3_4_b8_b20
            · exact ok_root_10_3_4_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3919)
            · exact ok_root_10_3_4_b8_b22
            · exact ok_root_10_3_4_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3941)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
            · exact ok_root_10_3_4_b8_b24
            · exact ok_root_10_3_4_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3940)
            · exact ok_root_10_3_4_b8_b26
            · exact ok_root_10_3_4_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3941)
            · exact ok_root_10_3_4_b8_b28
            · exact ok_root_10_3_4_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3943)
            · exact ok_root_10_3_4_b8_b30
            · exact ok_root_10_3_4_b8_b31

private theorem ok_root_10_3_4_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.l suffix3964 = some suffix3965 := by decide +kernel

private theorem ok_root_10_3_4_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.r suffix3965 = some suffix3966 := by decide +kernel

private theorem ok_root_10_3_4_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.l suffix3966 = some suffix3999 := by decide +kernel

private theorem ok_root_10_3_4_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.r suffix3999 = some suffix4032 := by decide +kernel

private theorem ok_root_10_3_4_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.l suffix4032 = some suffix4065 := by decide +kernel

private theorem ok_root_10_3_4_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.r suffix4065 = some suffix4098 := by decide +kernel

private theorem ok_root_10_3_4_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.l suffix4098 = some suffix4131 := by decide +kernel

private theorem ok_root_10_3_4_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.r suffix4131 = some suffix4164 := by decide +kernel

private theorem ok_root_10_3_4_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.l suffix4164 = some suffix4165 := by decide +kernel

private theorem ok_root_10_3_4_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.r suffix4165 = some suffix4166 := by decide +kernel

private theorem ok_root_10_3_4_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.l suffix4166 = some suffix4199 := by decide +kernel

private theorem ok_root_10_3_4_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.r suffix4199 = some suffix4232 := by decide +kernel

private theorem ok_root_10_3_4_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.l suffix4232 = some suffix4265 := by decide +kernel

private theorem ok_root_10_3_4_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.r suffix4265 = some suffix4297 := by decide +kernel

private theorem ok_root_10_3_4_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.l suffix4297 = some suffix4330 := by decide +kernel

private theorem ok_root_10_3_4_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.r suffix4330 = some suffix4363 := by decide +kernel

private theorem ok_root_10_3_4_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.l suffix4363 = some suffix4364 := by decide +kernel

private theorem ok_root_10_3_4_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.r suffix4364 = some suffix4365 := by decide +kernel

private theorem ok_root_10_3_4_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.l suffix4365 = some suffix4395 := by decide +kernel

private theorem ok_root_10_3_4_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.r suffix4395 = some suffix4396 := by decide +kernel

private theorem ok_root_10_3_4_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.l suffix4396 = some suffix4397 := by decide +kernel

private theorem ok_root_10_3_4_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.r suffix4397 = some suffix4398 := by decide +kernel

private theorem ok_root_10_3_4_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.l suffix4398 = some suffix4431 := by decide +kernel

private theorem ok_root_10_3_4_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.r suffix4431 = some suffix4464 := by decide +kernel

private theorem ok_root_10_3_4_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.l suffix4464 = some suffix4465 := by decide +kernel

private theorem ok_root_10_3_4_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.r suffix4465 = some suffix4466 := by decide +kernel

private theorem ok_root_10_3_4_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.l suffix4466 = some suffix4494 := by decide +kernel

private theorem ok_root_10_3_4_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.r suffix4494 = some suffix4495 := by decide +kernel

private theorem ok_root_10_3_4_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.l suffix4495 = some suffix4496 := by decide +kernel

private theorem ok_root_10_3_4_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.r suffix4496 = some suffix4497 := by decide +kernel

private theorem ok_root_10_3_4_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.l suffix4497 = some suffix4530 := by decide +kernel

private theorem ok_root_10_3_4_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.r suffix4530 = some suffix4563 := by decide +kernel

private theorem ok_root_10_3_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_11.l T2_1.r T3_10.l T4_3.l T5_4.r suffix3963 = some suffix4563 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.r T3_10.l T4_3.l T5_4.r suffix3964 = some suffix4563
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4363)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3965)
            · exact ok_root_10_3_4_b9_b0
            · exact ok_root_10_3_4_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3999)
            · exact ok_root_10_3_4_b9_b2
            · exact ok_root_10_3_4_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
            · exact ok_root_10_3_4_b9_b4
            · exact ok_root_10_3_4_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4131)
            · exact ok_root_10_3_4_b9_b6
            · exact ok_root_10_3_4_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
            · exact ok_root_10_3_4_b9_b8
            · exact ok_root_10_3_4_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4199)
            · exact ok_root_10_3_4_b9_b10
            · exact ok_root_10_3_4_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
            · exact ok_root_10_3_4_b9_b12
            · exact ok_root_10_3_4_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4330)
            · exact ok_root_10_3_4_b9_b14
            · exact ok_root_10_3_4_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4464)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4364)
            · exact ok_root_10_3_4_b9_b16
            · exact ok_root_10_3_4_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4395)
            · exact ok_root_10_3_4_b9_b18
            · exact ok_root_10_3_4_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4397)
            · exact ok_root_10_3_4_b9_b20
            · exact ok_root_10_3_4_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4431)
            · exact ok_root_10_3_4_b9_b22
            · exact ok_root_10_3_4_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4495)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4465)
            · exact ok_root_10_3_4_b9_b24
            · exact ok_root_10_3_4_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4494)
            · exact ok_root_10_3_4_b9_b26
            · exact ok_root_10_3_4_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4496)
            · exact ok_root_10_3_4_b9_b28
            · exact ok_root_10_3_4_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4530)
            · exact ok_root_10_3_4_b9_b30
            · exact ok_root_10_3_4_b9_b31

private theorem ok_root_10_3_4_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.r.l T5_4.l.l suffix4564 = some suffix4565 := by decide +kernel

private theorem ok_root_10_3_4_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.r.l T5_4.l.r suffix4565 = some suffix4597 := by decide +kernel

private theorem ok_root_10_3_4_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.r.r T5_4.l.l suffix4597 = some suffix4597 := by decide +kernel

private theorem ok_root_10_3_4_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.r.r T5_4.l.r suffix4597 = some suffix4598 := by decide +kernel

private theorem ok_root_10_3_4_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.r.l T5_4.l.l suffix4598 = some suffix4599 := by decide +kernel

private theorem ok_root_10_3_4_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.r.l T5_4.l.r suffix4599 = some suffix4632 := by decide +kernel

private theorem ok_root_10_3_4_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.r.r T5_4.l.l suffix4632 = some suffix4632 := by decide +kernel

private theorem ok_root_10_3_4_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.r.r T5_4.l.r suffix4632 = some suffix4633 := by decide +kernel

private theorem ok_root_10_3_4_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.r.l T5_4.l.l suffix4633 = some suffix4634 := by decide +kernel

private theorem ok_root_10_3_4_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.r.l T5_4.l.r suffix4634 = some suffix4667 := by decide +kernel

private theorem ok_root_10_3_4_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.r.r T5_4.l.l suffix4667 = some suffix4668 := by decide +kernel

private theorem ok_root_10_3_4_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.r.r T5_4.l.r suffix4668 = some suffix4669 := by decide +kernel

private theorem ok_root_10_3_4_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.r.l T5_4.l.l suffix4669 = some suffix4670 := by decide +kernel

private theorem ok_root_10_3_4_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.r.l T5_4.l.r suffix4670 = some suffix4703 := by decide +kernel

private theorem ok_root_10_3_4_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.l.l.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.r.r T5_4.l.l suffix4703 = some suffix4704 := by decide +kernel

private theorem ok_root_10_3_4_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.l.r.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.r.r T5_4.l.r suffix4704 = some suffix4729 := by decide +kernel

private theorem ok_root_10_3_4_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.r.l T5_4.l.l suffix4729 = some suffix4730 := by decide +kernel

private theorem ok_root_10_3_4_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.r.l T5_4.l.r suffix4730 = some suffix4745 := by decide +kernel

private theorem ok_root_10_3_4_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.r.r T5_4.l.l suffix4745 = some suffix4745 := by decide +kernel

private theorem ok_root_10_3_4_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.r.r T5_4.l.r suffix4745 = some suffix4746 := by decide +kernel

private theorem ok_root_10_3_4_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.r.l T5_4.l.l suffix4746 = some suffix4747 := by decide +kernel

private theorem ok_root_10_3_4_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.r.l T5_4.l.r suffix4747 = some suffix4768 := by decide +kernel

private theorem ok_root_10_3_4_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.r.r T5_4.l.l suffix4768 = some suffix4768 := by decide +kernel

private theorem ok_root_10_3_4_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.r.r T5_4.l.r suffix4768 = some suffix4769 := by decide +kernel

private theorem ok_root_10_3_4_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.r.l T5_4.l.l suffix4769 = some suffix4770 := by decide +kernel

private theorem ok_root_10_3_4_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.r.l T5_4.l.r suffix4770 = some suffix4791 := by decide +kernel

private theorem ok_root_10_3_4_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.r.r T5_4.l.l suffix4791 = some suffix4791 := by decide +kernel

private theorem ok_root_10_3_4_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.r.r T5_4.l.r suffix4791 = some suffix4792 := by decide +kernel

private theorem ok_root_10_3_4_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.r.l T5_4.l.l suffix4792 = some suffix4793 := by decide +kernel

private theorem ok_root_10_3_4_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.r.l T5_4.l.r suffix4793 = some suffix4818 := by decide +kernel

private theorem ok_root_10_3_4_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.l.l.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.r.r T5_4.l.l suffix4818 = some suffix4819 := by decide +kernel

private theorem ok_root_10_3_4_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.l.r.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.r.r T5_4.l.r suffix4819 = some suffix4838 := by decide +kernel

private theorem ok_root_10_3_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_11.l T2_1.r T3_10.l T4_3.r T5_4.l suffix4563 = some suffix4838 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.r T3_10.l T4_3.r T5_4.l suffix4564 = some suffix4838
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4729)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4598)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4565)
            · exact ok_root_10_3_4_b10_b0
            · exact ok_root_10_3_4_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4597)
            · exact ok_root_10_3_4_b10_b2
            · exact ok_root_10_3_4_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4599)
            · exact ok_root_10_3_4_b10_b4
            · exact ok_root_10_3_4_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
            · exact ok_root_10_3_4_b10_b6
            · exact ok_root_10_3_4_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4669)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4634)
            · exact ok_root_10_3_4_b10_b8
            · exact ok_root_10_3_4_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4668)
            · exact ok_root_10_3_4_b10_b10
            · exact ok_root_10_3_4_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4670)
            · exact ok_root_10_3_4_b10_b12
            · exact ok_root_10_3_4_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4704)
            · exact ok_root_10_3_4_b10_b14
            · exact ok_root_10_3_4_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4769)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4746)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4730)
            · exact ok_root_10_3_4_b10_b16
            · exact ok_root_10_3_4_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4745)
            · exact ok_root_10_3_4_b10_b18
            · exact ok_root_10_3_4_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4747)
            · exact ok_root_10_3_4_b10_b20
            · exact ok_root_10_3_4_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4768)
            · exact ok_root_10_3_4_b10_b22
            · exact ok_root_10_3_4_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4792)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4770)
            · exact ok_root_10_3_4_b10_b24
            · exact ok_root_10_3_4_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4791)
            · exact ok_root_10_3_4_b10_b26
            · exact ok_root_10_3_4_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4793)
            · exact ok_root_10_3_4_b10_b28
            · exact ok_root_10_3_4_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4819)
            · exact ok_root_10_3_4_b10_b30
            · exact ok_root_10_3_4_b10_b31

private theorem ok_root_10_3_4_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.l suffix4839 = some suffix4872 := by decide +kernel

private theorem ok_root_10_3_4_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.r suffix4872 = some suffix4905 := by decide +kernel

private theorem ok_root_10_3_4_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.l suffix4905 = some suffix4922 := by decide +kernel

private theorem ok_root_10_3_4_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.r suffix4922 = some suffix4923 := by decide +kernel

private theorem ok_root_10_3_4_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.l suffix4923 = some suffix4956 := by decide +kernel

private theorem ok_root_10_3_4_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.r suffix4956 = some suffix4989 := by decide +kernel

private theorem ok_root_10_3_4_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.l suffix4989 = some suffix5018 := by decide +kernel

private theorem ok_root_10_3_4_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.r suffix5018 = some suffix5051 := by decide +kernel

private theorem ok_root_10_3_4_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.l suffix5051 = some suffix5084 := by decide +kernel

private theorem ok_root_10_3_4_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.r suffix5084 = some suffix5117 := by decide +kernel

private theorem ok_root_10_3_4_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.l suffix5117 = some suffix5143 := by decide +kernel

private theorem ok_root_10_3_4_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.r suffix5143 = some suffix5144 := by decide +kernel

private theorem ok_root_10_3_4_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.l suffix5144 = some suffix5177 := by decide +kernel

private theorem ok_root_10_3_4_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.r suffix5177 = some suffix5210 := by decide +kernel

private theorem ok_root_10_3_4_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.l suffix5210 = some suffix5243 := by decide +kernel

private theorem ok_root_10_3_4_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.r suffix5243 = some suffix5276 := by decide +kernel

private theorem ok_root_10_3_4_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.l suffix5276 = some suffix5306 := by decide +kernel

private theorem ok_root_10_3_4_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.r.l T5_4.r.r suffix5306 = some suffix5339 := by decide +kernel

private theorem ok_root_10_3_4_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.l suffix5339 = some suffix5347 := by decide +kernel

private theorem ok_root_10_3_4_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.r.r T5_4.r.r suffix5347 = some suffix5366 := by decide +kernel

private theorem ok_root_10_3_4_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.l suffix5366 = some suffix5399 := by decide +kernel

private theorem ok_root_10_3_4_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.r.l T5_4.r.r suffix5399 = some suffix5432 := by decide +kernel

private theorem ok_root_10_3_4_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.l suffix5432 = some suffix5458 := by decide +kernel

private theorem ok_root_10_3_4_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.r.r T5_4.r.r suffix5458 = some suffix5491 := by decide +kernel

private theorem ok_root_10_3_4_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.l suffix5491 = some suffix5524 := by decide +kernel

private theorem ok_root_10_3_4_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.r.l T5_4.r.r suffix5524 = some suffix5557 := by decide +kernel

private theorem ok_root_10_3_4_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.l suffix5557 = some suffix5584 := by decide +kernel

private theorem ok_root_10_3_4_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.r.r T5_4.r.r suffix5584 = some suffix5612 := by decide +kernel

private theorem ok_root_10_3_4_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.l suffix5612 = some suffix5645 := by decide +kernel

private theorem ok_root_10_3_4_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.r.l T5_4.r.r suffix5645 = some suffix5678 := by decide +kernel

private theorem ok_root_10_3_4_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.l suffix5678 = some suffix5711 := by decide +kernel

private theorem ok_root_10_3_4_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.r.r T5_4.r.r suffix5711 = some suffix5744 := by decide +kernel

private theorem ok_root_10_3_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_11.l T2_1.r T3_10.l T4_3.r T5_4.r suffix4838 = some suffix5744 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.r T3_10.l T4_3.r T5_4.r suffix4839 = some suffix5744
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5276)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5051)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4923)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4872)
            · exact ok_root_10_3_4_b11_b0
            · exact ok_root_10_3_4_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4922)
            · exact ok_root_10_3_4_b11_b2
            · exact ok_root_10_3_4_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4956)
            · exact ok_root_10_3_4_b11_b4
            · exact ok_root_10_3_4_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5018)
            · exact ok_root_10_3_4_b11_b6
            · exact ok_root_10_3_4_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5144)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5084)
            · exact ok_root_10_3_4_b11_b8
            · exact ok_root_10_3_4_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5143)
            · exact ok_root_10_3_4_b11_b10
            · exact ok_root_10_3_4_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5177)
            · exact ok_root_10_3_4_b11_b12
            · exact ok_root_10_3_4_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
            · exact ok_root_10_3_4_b11_b14
            · exact ok_root_10_3_4_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5491)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5366)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5306)
            · exact ok_root_10_3_4_b11_b16
            · exact ok_root_10_3_4_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
            · exact ok_root_10_3_4_b11_b18
            · exact ok_root_10_3_4_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5399)
            · exact ok_root_10_3_4_b11_b20
            · exact ok_root_10_3_4_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5458)
            · exact ok_root_10_3_4_b11_b22
            · exact ok_root_10_3_4_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5612)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5524)
            · exact ok_root_10_3_4_b11_b24
            · exact ok_root_10_3_4_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5584)
            · exact ok_root_10_3_4_b11_b26
            · exact ok_root_10_3_4_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5645)
            · exact ok_root_10_3_4_b11_b28
            · exact ok_root_10_3_4_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5711)
            · exact ok_root_10_3_4_b11_b30
            · exact ok_root_10_3_4_b11_b31

private theorem ok_root_10_3_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_11.l T2_1.r T3_10.r T4_3.l T5_4.l suffix5744 = some suffix5858 := by decide +kernel

private theorem ok_root_10_3_4_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.l suffix5859 = some suffix5890 := by decide +kernel

private theorem ok_root_10_3_4_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.r suffix5890 = some suffix5923 := by decide +kernel

private theorem ok_root_10_3_4_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.l suffix5923 = some suffix5956 := by decide +kernel

private theorem ok_root_10_3_4_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.r suffix5956 = some suffix5989 := by decide +kernel

private theorem ok_root_10_3_4_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.l suffix5989 = some suffix5990 := by decide +kernel

private theorem ok_root_10_3_4_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.r suffix5990 = some suffix5991 := by decide +kernel

private theorem ok_root_10_3_4_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.l suffix5991 = some suffix5992 := by decide +kernel

private theorem ok_root_10_3_4_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.r suffix5992 = some suffix5993 := by decide +kernel

private theorem ok_root_10_3_4_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.l suffix5993 = some suffix6023 := by decide +kernel

private theorem ok_root_10_3_4_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.r suffix6023 = some suffix6054 := by decide +kernel

private theorem ok_root_10_3_4_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.l suffix6054 = some suffix6087 := by decide +kernel

private theorem ok_root_10_3_4_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.r suffix6087 = some suffix6120 := by decide +kernel

private theorem ok_root_10_3_4_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.l suffix6120 = some suffix6121 := by decide +kernel

private theorem ok_root_10_3_4_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.r suffix6121 = some suffix6122 := by decide +kernel

private theorem ok_root_10_3_4_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.l suffix6122 = some suffix6123 := by decide +kernel

private theorem ok_root_10_3_4_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.r suffix6123 = some suffix6124 := by decide +kernel

private theorem ok_root_10_3_4_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.l suffix6124 = some suffix6125 := by decide +kernel

private theorem ok_root_10_3_4_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.r.l T4_3.l.l T5_4.r.r suffix6125 = some suffix6126 := by decide +kernel

private theorem ok_root_10_3_4_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.l suffix6126 = some suffix6154 := by decide +kernel

private theorem ok_root_10_3_4_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.r.l T4_3.l.r T5_4.r.r suffix6154 = some suffix6187 := by decide +kernel

private theorem ok_root_10_3_4_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.l suffix6187 = some suffix6187 := by decide +kernel

private theorem ok_root_10_3_4_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.r.r T4_3.l.l T5_4.r.r suffix6187 = some suffix6188 := by decide +kernel

private theorem ok_root_10_3_4_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.l suffix6188 = some suffix6189 := by decide +kernel

private theorem ok_root_10_3_4_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.r.r T4_3.l.r T5_4.r.r suffix6189 = some suffix6190 := by decide +kernel

private theorem ok_root_10_3_4_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.l suffix6190 = some suffix6191 := by decide +kernel

private theorem ok_root_10_3_4_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.r.l T4_3.l.l T5_4.r.r suffix6191 = some suffix6192 := by decide +kernel

private theorem ok_root_10_3_4_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.l suffix6192 = some suffix6223 := by decide +kernel

private theorem ok_root_10_3_4_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.r.l T4_3.l.r T5_4.r.r suffix6223 = some suffix6256 := by decide +kernel

private theorem ok_root_10_3_4_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.l suffix6256 = some suffix6256 := by decide +kernel

private theorem ok_root_10_3_4_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.r.r T4_3.l.l T5_4.r.r suffix6256 = some suffix6257 := by decide +kernel

private theorem ok_root_10_3_4_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.l suffix6257 = some suffix6258 := by decide +kernel

private theorem ok_root_10_3_4_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.r.r T4_3.l.r T5_4.r.r suffix6258 = some suffix6259 := by decide +kernel

private theorem ok_root_10_3_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_11.l T2_1.r T3_10.r T4_3.l T5_4.r suffix5858 = some suffix6259 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.r T3_10.r T4_3.l T5_4.r suffix5859 = some suffix6259
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6124)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5993)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5989)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5890)
            · exact ok_root_10_3_4_b13_b0
            · exact ok_root_10_3_4_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5956)
            · exact ok_root_10_3_4_b13_b2
            · exact ok_root_10_3_4_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5990)
            · exact ok_root_10_3_4_b13_b4
            · exact ok_root_10_3_4_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5992)
            · exact ok_root_10_3_4_b13_b6
            · exact ok_root_10_3_4_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6023)
            · exact ok_root_10_3_4_b13_b8
            · exact ok_root_10_3_4_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6087)
            · exact ok_root_10_3_4_b13_b10
            · exact ok_root_10_3_4_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6121)
            · exact ok_root_10_3_4_b13_b12
            · exact ok_root_10_3_4_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6123)
            · exact ok_root_10_3_4_b13_b14
            · exact ok_root_10_3_4_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6190)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6187)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6125)
            · exact ok_root_10_3_4_b13_b16
            · exact ok_root_10_3_4_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6154)
            · exact ok_root_10_3_4_b13_b18
            · exact ok_root_10_3_4_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6187)
            · exact ok_root_10_3_4_b13_b20
            · exact ok_root_10_3_4_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6189)
            · exact ok_root_10_3_4_b13_b22
            · exact ok_root_10_3_4_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6191)
            · exact ok_root_10_3_4_b13_b24
            · exact ok_root_10_3_4_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6223)
            · exact ok_root_10_3_4_b13_b26
            · exact ok_root_10_3_4_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6256)
            · exact ok_root_10_3_4_b13_b28
            · exact ok_root_10_3_4_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6258)
            · exact ok_root_10_3_4_b13_b30
            · exact ok_root_10_3_4_b13_b31

private theorem ok_root_10_3_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_11.l T2_1.r T3_10.r T4_3.r T5_4.l suffix6259 = some suffix6379 := by decide +kernel

private theorem ok_root_10_3_4_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.r.l T4_3.r.l T5_4.r.l suffix6380 = some suffix6413 := by decide +kernel

private theorem ok_root_10_3_4_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.r.l T4_3.r.l T5_4.r.r suffix6413 = some suffix6446 := by decide +kernel

private theorem ok_root_10_3_4_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.r.l T4_3.r.r T5_4.r.l suffix6446 = some suffix6472 := by decide +kernel

private theorem ok_root_10_3_4_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.r.l T4_3.r.r T5_4.r.r suffix6472 = some suffix6505 := by decide +kernel

private theorem ok_root_10_3_4_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.r.r T4_3.r.l T5_4.r.l suffix6505 = some suffix6506 := by decide +kernel

private theorem ok_root_10_3_4_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.r.r T4_3.r.l T5_4.r.r suffix6506 = some suffix6507 := by decide +kernel

private theorem ok_root_10_3_4_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.l T3_10.r.r T4_3.r.r T5_4.r.l suffix6507 = some suffix6508 := by decide +kernel

private theorem ok_root_10_3_4_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.l T3_10.r.r T4_3.r.r T5_4.r.r suffix6508 = some suffix6509 := by decide +kernel

private theorem ok_root_10_3_4_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.r.l T4_3.r.l T5_4.r.l suffix6509 = some suffix6542 := by decide +kernel

private theorem ok_root_10_3_4_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.r.l T4_3.r.l T5_4.r.r suffix6542 = some suffix6575 := by decide +kernel

private theorem ok_root_10_3_4_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.r.l T4_3.r.r T5_4.r.l suffix6575 = some suffix6608 := by decide +kernel

private theorem ok_root_10_3_4_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.r.l T4_3.r.r T5_4.r.r suffix6608 = some suffix6641 := by decide +kernel

private theorem ok_root_10_3_4_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.r.r T4_3.r.l T5_4.r.l suffix6641 = some suffix6642 := by decide +kernel

private theorem ok_root_10_3_4_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.r.r T4_3.r.l T5_4.r.r suffix6642 = some suffix6643 := by decide +kernel

private theorem ok_root_10_3_4_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.r.r T3_10.r.r T4_3.r.r T5_4.r.l suffix6643 = some suffix6644 := by decide +kernel

private theorem ok_root_10_3_4_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.r.r T3_10.r.r T4_3.r.r T5_4.r.r suffix6644 = some suffix6645 := by decide +kernel

private theorem ok_root_10_3_4_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.r.l T4_3.r.l T5_4.r.l suffix6645 = some suffix6675 := by decide +kernel

private theorem ok_root_10_3_4_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.r.l T4_3.r.l T5_4.r.r suffix6675 = some suffix6708 := by decide +kernel

private theorem ok_root_10_3_4_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.r.l T4_3.r.r T5_4.r.l suffix6708 = some suffix6725 := by decide +kernel

private theorem ok_root_10_3_4_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.r.l T4_3.r.r T5_4.r.r suffix6725 = some suffix6757 := by decide +kernel

private theorem ok_root_10_3_4_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.r.r T4_3.r.l T5_4.r.l suffix6757 = some suffix6758 := by decide +kernel

private theorem ok_root_10_3_4_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.r.r T4_3.r.l T5_4.r.r suffix6758 = some suffix6759 := by decide +kernel

private theorem ok_root_10_3_4_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.l T3_10.r.r T4_3.r.r T5_4.r.l suffix6759 = some suffix6760 := by decide +kernel

private theorem ok_root_10_3_4_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.l T3_10.r.r T4_3.r.r T5_4.r.r suffix6760 = some suffix6761 := by decide +kernel

private theorem ok_root_10_3_4_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.r.l T4_3.r.l T5_4.r.l suffix6761 = some suffix6794 := by decide +kernel

private theorem ok_root_10_3_4_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.r.l T4_3.r.l T5_4.r.r suffix6794 = some suffix6827 := by decide +kernel

private theorem ok_root_10_3_4_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.r.l T4_3.r.r T5_4.r.l suffix6827 = some suffix6857 := by decide +kernel

private theorem ok_root_10_3_4_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.r.l T4_3.r.r T5_4.r.r suffix6857 = some suffix6890 := by decide +kernel

private theorem ok_root_10_3_4_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.r.r T4_3.r.l T5_4.r.l suffix6890 = some suffix6891 := by decide +kernel

private theorem ok_root_10_3_4_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.r.r T4_3.r.l T5_4.r.r suffix6891 = some suffix6892 := by decide +kernel

private theorem ok_root_10_3_4_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_11.l.r T2_1.r.r T3_10.r.r T4_3.r.r T5_4.r.l suffix6892 = some suffix6893 := by decide +kernel

private theorem ok_root_10_3_4_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_11.l.r T2_1.r.r T3_10.r.r T4_3.r.r T5_4.r.r suffix6893 = some suffix6894 := by decide +kernel

private theorem ok_root_10_3_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_11.l T2_1.r T3_10.r T4_3.r T5_4.r suffix6379 = some suffix6894 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.r T3_10.r T4_3.r T5_4.r suffix6380 = some suffix6894
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6645)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6509)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6413)
            · exact ok_root_10_3_4_b15_b0
            · exact ok_root_10_3_4_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6472)
            · exact ok_root_10_3_4_b15_b2
            · exact ok_root_10_3_4_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6506)
            · exact ok_root_10_3_4_b15_b4
            · exact ok_root_10_3_4_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6508)
            · exact ok_root_10_3_4_b15_b6
            · exact ok_root_10_3_4_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6542)
            · exact ok_root_10_3_4_b15_b8
            · exact ok_root_10_3_4_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6608)
            · exact ok_root_10_3_4_b15_b10
            · exact ok_root_10_3_4_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6642)
            · exact ok_root_10_3_4_b15_b12
            · exact ok_root_10_3_4_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6644)
            · exact ok_root_10_3_4_b15_b14
            · exact ok_root_10_3_4_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6761)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6757)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6675)
            · exact ok_root_10_3_4_b15_b16
            · exact ok_root_10_3_4_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6725)
            · exact ok_root_10_3_4_b15_b18
            · exact ok_root_10_3_4_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
            · exact ok_root_10_3_4_b15_b20
            · exact ok_root_10_3_4_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6760)
            · exact ok_root_10_3_4_b15_b22
            · exact ok_root_10_3_4_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6890)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6794)
            · exact ok_root_10_3_4_b15_b24
            · exact ok_root_10_3_4_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6857)
            · exact ok_root_10_3_4_b15_b26
            · exact ok_root_10_3_4_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6891)
            · exact ok_root_10_3_4_b15_b28
            · exact ok_root_10_3_4_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6893)
            · exact ok_root_10_3_4_b15_b30
            · exact ok_root_10_3_4_b15_b31

private theorem ok_root_10_3_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_11.r T2_1.l T3_10.l T4_3.l T5_4.l suffix6894 = some suffix6895 := by decide +kernel

private theorem ok_root_10_3_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_11.r T2_1.l T3_10.l T4_3.l T5_4.r suffix6895 = some suffix6900 := by decide +kernel

private theorem ok_root_10_3_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_11.r T2_1.l T3_10.l T4_3.r T5_4.l suffix6900 = some suffix6901 := by decide +kernel

private theorem ok_root_10_3_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_11.r T2_1.l T3_10.l T4_3.r T5_4.r suffix6901 = some suffix6914 := by decide +kernel

private theorem ok_root_10_3_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_11.r T2_1.l T3_10.r T4_3.l T5_4.l suffix6914 = some suffix6914 := by decide +kernel

private theorem ok_root_10_3_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_11.r T2_1.l T3_10.r T4_3.l T5_4.r suffix6914 = some suffix6915 := by decide +kernel

private theorem ok_root_10_3_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_11.r T2_1.l T3_10.r T4_3.r T5_4.l suffix6915 = some suffix6915 := by decide +kernel

private theorem ok_root_10_3_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_11.r T2_1.l T3_10.r T4_3.r T5_4.r suffix6915 = some suffix6918 := by decide +kernel

private theorem ok_root_10_3_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_11.r T2_1.r T3_10.l T4_3.l T5_4.l suffix6918 = some suffix6919 := by decide +kernel

private theorem ok_root_10_3_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_11.r T2_1.r T3_10.l T4_3.l T5_4.r suffix6919 = some suffix6928 := by decide +kernel

private theorem ok_root_10_3_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_11.r T2_1.r T3_10.l T4_3.r T5_4.l suffix6928 = some suffix6935 := by decide +kernel

private theorem ok_root_10_3_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_11.r T2_1.r T3_10.l T4_3.r T5_4.r suffix6935 = some suffix7168 := by decide +kernel

private theorem ok_root_10_3_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_11.r T2_1.r T3_10.r T4_3.l T5_4.l suffix7168 = some suffix7169 := by decide +kernel

private theorem ok_root_10_3_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_11.r T2_1.r T3_10.r T4_3.l T5_4.r suffix7169 = some suffix7176 := by decide +kernel

private theorem ok_root_10_3_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_11.r T2_1.r T3_10.r T4_3.r T5_4.l suffix7176 = some suffix7179 := by decide +kernel

private theorem ok_root_10_3_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_11.r T2_1.r T3_10.r T4_3.r T5_4.r suffix7179 = some suffix7311 := by decide +kernel

private theorem ok_root_10_3_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_10.v).add T4_3.v).add T5_4.v) T1_11 T2_1 T3_10 T4_3 T5_4 suffix2618 = some suffix7311 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_1 T3_10 T4_3 T5_4 suffix2619 = some suffix7311
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6894)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3678)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3366)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2722)
            · exact ok_root_10_3_4_b0
            · exact ok_root_10_3_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3108)
            · exact ok_root_10_3_4_b2
            · exact ok_root_10_3_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3381)
            · exact ok_root_10_3_4_b4
            · exact ok_root_10_3_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3539)
            · exact ok_root_10_3_4_b6
            · exact ok_root_10_3_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5744)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4563)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3963)
            · exact ok_root_10_3_4_b8
            · exact ok_root_10_3_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4838)
            · exact ok_root_10_3_4_b10
            · exact ok_root_10_3_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5858)
            · exact ok_root_10_3_4_b12
            · exact ok_root_10_3_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6379)
            · exact ok_root_10_3_4_b14
            · exact ok_root_10_3_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6918)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6895)
            · exact ok_root_10_3_4_b16
            · exact ok_root_10_3_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6901)
            · exact ok_root_10_3_4_b18
            · exact ok_root_10_3_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6914)
            · exact ok_root_10_3_4_b20
            · exact ok_root_10_3_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6915)
            · exact ok_root_10_3_4_b22
            · exact ok_root_10_3_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6919)
            · exact ok_root_10_3_4_b24
            · exact ok_root_10_3_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6935)
            · exact ok_root_10_3_4_b26
            · exact ok_root_10_3_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7169)
            · exact ok_root_10_3_4_b28
            · exact ok_root_10_3_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7179)
            · exact ok_root_10_3_4_b30
            · exact ok_root_10_3_4_b31

private theorem ok_root_10_3_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_1.l T3_10.l T4_3.l T5_5.l suffix7312 = some suffix7380 := by decide +kernel

private theorem ok_root_10_3_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_1.l T3_10.l T4_3.l T5_5.r suffix7380 = some suffix7381 := by decide +kernel

private theorem ok_root_10_3_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_1.l T3_10.l T4_3.r T5_5.l suffix7381 = some suffix7490 := by decide +kernel

private theorem ok_root_10_3_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_1.l T3_10.l T4_3.r T5_5.r suffix7490 = some suffix7491 := by decide +kernel

private theorem ok_root_10_3_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_1.l T3_10.r T4_3.l T5_5.l suffix7491 = some suffix7540 := by decide +kernel

private theorem ok_root_10_3_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_1.l T3_10.r T4_3.l T5_5.r suffix7540 = some suffix7541 := by decide +kernel

private theorem ok_root_10_3_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_1.l T3_10.r T4_3.r T5_5.l suffix7541 = some suffix7677 := by decide +kernel

private theorem ok_root_10_3_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_1.l T3_10.r T4_3.r T5_5.r suffix7677 = some suffix7684 := by decide +kernel

private theorem ok_root_10_3_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_1.r T3_10.l T4_3.l T5_5.l suffix7684 = some suffix7864 := by decide +kernel

private theorem ok_root_10_3_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_1.r T3_10.l T4_3.l T5_5.r suffix7864 = some suffix7865 := by decide +kernel

private theorem ok_root_10_3_5_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.r.l T5_5.l.l suffix7866 = some suffix7891 := by decide +kernel

private theorem ok_root_10_3_5_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.r.l T5_5.l.r suffix7891 = some suffix7892 := by decide +kernel

private theorem ok_root_10_3_5_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.r.r T5_5.l.l suffix7892 = some suffix7893 := by decide +kernel

private theorem ok_root_10_3_5_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.l T3_10.l.l T4_3.r.r T5_5.l.r suffix7893 = some suffix7894 := by decide +kernel

private theorem ok_root_10_3_5_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.r.l T5_5.l.l suffix7894 = some suffix7927 := by decide +kernel

private theorem ok_root_10_3_5_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.r.l T5_5.l.r suffix7927 = some suffix7951 := by decide +kernel

private theorem ok_root_10_3_5_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.r.r T5_5.l.l suffix7951 = some suffix7982 := by decide +kernel

private theorem ok_root_10_3_5_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.l T3_10.l.r T4_3.r.r T5_5.l.r suffix7982 = some suffix7993 := by decide +kernel

private theorem ok_root_10_3_5_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.r.l T5_5.l.l suffix7993 = some suffix8015 := by decide +kernel

private theorem ok_root_10_3_5_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.r.l T5_5.l.r suffix8015 = some suffix8016 := by decide +kernel

private theorem ok_root_10_3_5_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.r.r T5_5.l.l suffix8016 = some suffix8017 := by decide +kernel

private theorem ok_root_10_3_5_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.r T3_10.l.l T4_3.r.r T5_5.l.r suffix8017 = some suffix8017 := by decide +kernel

private theorem ok_root_10_3_5_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.r.l T5_5.l.l suffix8017 = some suffix8050 := by decide +kernel

private theorem ok_root_10_3_5_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.r.l T5_5.l.r suffix8050 = some suffix8051 := by decide +kernel

private theorem ok_root_10_3_5_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.r.r T5_5.l.l suffix8051 = some suffix8076 := by decide +kernel

private theorem ok_root_10_3_5_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.r T3_10.l.r T4_3.r.r T5_5.l.r suffix8076 = some suffix8077 := by decide +kernel

private theorem ok_root_10_3_5_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.r.l T5_5.l.l suffix8077 = some suffix8100 := by decide +kernel

private theorem ok_root_10_3_5_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.r.l T5_5.l.r suffix8100 = some suffix8101 := by decide +kernel

private theorem ok_root_10_3_5_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.r.r T5_5.l.l suffix8101 = some suffix8112 := by decide +kernel

private theorem ok_root_10_3_5_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.l T3_10.l.l T4_3.r.r T5_5.l.r suffix8112 = some suffix8113 := by decide +kernel

private theorem ok_root_10_3_5_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.r.l T5_5.l.l suffix8113 = some suffix8146 := by decide +kernel

private theorem ok_root_10_3_5_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.r.l T5_5.l.r suffix8146 = some suffix8147 := by decide +kernel

private theorem ok_root_10_3_5_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.r.r T5_5.l.l suffix8147 = some suffix8180 := by decide +kernel

private theorem ok_root_10_3_5_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.l T3_10.l.r T4_3.r.r T5_5.l.r suffix8180 = some suffix8181 := by decide +kernel

private theorem ok_root_10_3_5_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.r.l T5_5.l.l suffix8181 = some suffix8205 := by decide +kernel

private theorem ok_root_10_3_5_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.r.l T5_5.l.r suffix8205 = some suffix8206 := by decide +kernel

private theorem ok_root_10_3_5_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.r.r T5_5.l.l suffix8206 = some suffix8225 := by decide +kernel

private theorem ok_root_10_3_5_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.r T3_10.l.l T4_3.r.r T5_5.l.r suffix8225 = some suffix8226 := by decide +kernel

private theorem ok_root_10_3_5_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.r.l T5_5.l.l suffix8226 = some suffix8259 := by decide +kernel

private theorem ok_root_10_3_5_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.r.l T5_5.l.r suffix8259 = some suffix8260 := by decide +kernel

private theorem ok_root_10_3_5_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.r.r T5_5.l.l suffix8260 = some suffix8293 := by decide +kernel

private theorem ok_root_10_3_5_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.r T3_10.l.r T4_3.r.r T5_5.l.r suffix8293 = some suffix8294 := by decide +kernel

private theorem ok_root_10_3_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_1.r T3_10.l T4_3.r T5_5.l suffix7865 = some suffix8294 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.r T3_10.l T4_3.r T5_5.l suffix7866 = some suffix8294
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8077)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7993)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7891)
            · exact ok_root_10_3_5_b10_b0
            · exact ok_root_10_3_5_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7893)
            · exact ok_root_10_3_5_b10_b2
            · exact ok_root_10_3_5_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7927)
            · exact ok_root_10_3_5_b10_b4
            · exact ok_root_10_3_5_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7982)
            · exact ok_root_10_3_5_b10_b6
            · exact ok_root_10_3_5_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8015)
            · exact ok_root_10_3_5_b10_b8
            · exact ok_root_10_3_5_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
            · exact ok_root_10_3_5_b10_b10
            · exact ok_root_10_3_5_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8050)
            · exact ok_root_10_3_5_b10_b12
            · exact ok_root_10_3_5_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8076)
            · exact ok_root_10_3_5_b10_b14
            · exact ok_root_10_3_5_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8181)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8113)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8100)
            · exact ok_root_10_3_5_b10_b16
            · exact ok_root_10_3_5_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8112)
            · exact ok_root_10_3_5_b10_b18
            · exact ok_root_10_3_5_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8146)
            · exact ok_root_10_3_5_b10_b20
            · exact ok_root_10_3_5_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8180)
            · exact ok_root_10_3_5_b10_b22
            · exact ok_root_10_3_5_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8226)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8205)
            · exact ok_root_10_3_5_b10_b24
            · exact ok_root_10_3_5_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8225)
            · exact ok_root_10_3_5_b10_b26
            · exact ok_root_10_3_5_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8259)
            · exact ok_root_10_3_5_b10_b28
            · exact ok_root_10_3_5_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8293)
            · exact ok_root_10_3_5_b10_b30
            · exact ok_root_10_3_5_b10_b31

private theorem ok_root_10_3_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_1.r T3_10.l T4_3.r T5_5.r suffix8294 = some suffix8301 := by decide +kernel

private theorem ok_root_10_3_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_1.r T3_10.r T4_3.l T5_5.l suffix8301 = some suffix8427 := by decide +kernel

private theorem ok_root_10_3_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_1.r T3_10.r T4_3.l T5_5.r suffix8427 = some suffix8428 := by decide +kernel

private theorem ok_root_10_3_5_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.l T3_10.r.l T4_3.r.l T5_5.l.l suffix8429 = some suffix8462 := by decide +kernel

private theorem ok_root_10_3_5_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.l T3_10.r.l T4_3.r.l T5_5.l.r suffix8462 = some suffix8495 := by decide +kernel

private theorem ok_root_10_3_5_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.l T3_10.r.l T4_3.r.r T5_5.l.l suffix8495 = some suffix8528 := by decide +kernel

private theorem ok_root_10_3_5_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.l T3_10.r.l T4_3.r.r T5_5.l.r suffix8528 = some suffix8552 := by decide +kernel

private theorem ok_root_10_3_5_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.l T3_10.r.r T4_3.r.l T5_5.l.l suffix8552 = some suffix8553 := by decide +kernel

private theorem ok_root_10_3_5_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.l T3_10.r.r T4_3.r.l T5_5.l.r suffix8553 = some suffix8554 := by decide +kernel

private theorem ok_root_10_3_5_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.l T3_10.r.r T4_3.r.r T5_5.l.l suffix8554 = some suffix8555 := by decide +kernel

private theorem ok_root_10_3_5_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.l T3_10.r.r T4_3.r.r T5_5.l.r suffix8555 = some suffix8556 := by decide +kernel

private theorem ok_root_10_3_5_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.r T3_10.r.l T4_3.r.l T5_5.l.l suffix8556 = some suffix8589 := by decide +kernel

private theorem ok_root_10_3_5_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.r T3_10.r.l T4_3.r.l T5_5.l.r suffix8589 = some suffix8621 := by decide +kernel

private theorem ok_root_10_3_5_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.r T3_10.r.l T4_3.r.r T5_5.l.l suffix8621 = some suffix8654 := by decide +kernel

private theorem ok_root_10_3_5_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.r T3_10.r.l T4_3.r.r T5_5.l.r suffix8654 = some suffix8655 := by decide +kernel

private theorem ok_root_10_3_5_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.r T3_10.r.r T4_3.r.l T5_5.l.l suffix8655 = some suffix8656 := by decide +kernel

private theorem ok_root_10_3_5_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.r T3_10.r.r T4_3.r.l T5_5.l.r suffix8656 = some suffix8657 := by decide +kernel

private theorem ok_root_10_3_5_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_1.r.r T3_10.r.r T4_3.r.r T5_5.l.l suffix8657 = some suffix8658 := by decide +kernel

private theorem ok_root_10_3_5_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_1.r.r T3_10.r.r T4_3.r.r T5_5.l.r suffix8658 = some suffix8659 := by decide +kernel

private theorem ok_root_10_3_5_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.l T3_10.r.l T4_3.r.l T5_5.l.l suffix8659 = some suffix8692 := by decide +kernel

private theorem ok_root_10_3_5_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.l T3_10.r.l T4_3.r.l T5_5.l.r suffix8692 = some suffix8724 := by decide +kernel

private theorem ok_root_10_3_5_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.l T3_10.r.l T4_3.r.r T5_5.l.l suffix8724 = some suffix8757 := by decide +kernel

private theorem ok_root_10_3_5_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.l T3_10.r.l T4_3.r.r T5_5.l.r suffix8757 = some suffix8790 := by decide +kernel

private theorem ok_root_10_3_5_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.l T3_10.r.r T4_3.r.l T5_5.l.l suffix8790 = some suffix8791 := by decide +kernel

private theorem ok_root_10_3_5_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.l T3_10.r.r T4_3.r.l T5_5.l.r suffix8791 = some suffix8792 := by decide +kernel

private theorem ok_root_10_3_5_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.l T3_10.r.r T4_3.r.r T5_5.l.l suffix8792 = some suffix8793 := by decide +kernel

private theorem ok_root_10_3_5_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.l T3_10.r.r T4_3.r.r T5_5.l.r suffix8793 = some suffix8794 := by decide +kernel

private theorem ok_root_10_3_5_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.r T3_10.r.l T4_3.r.l T5_5.l.l suffix8794 = some suffix8827 := by decide +kernel

private theorem ok_root_10_3_5_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.r T3_10.r.l T4_3.r.l T5_5.l.r suffix8827 = some suffix8828 := by decide +kernel

private theorem ok_root_10_3_5_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.r T3_10.r.l T4_3.r.r T5_5.l.l suffix8828 = some suffix8861 := by decide +kernel

private theorem ok_root_10_3_5_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.l.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.r T3_10.r.l T4_3.r.r T5_5.l.r suffix8861 = some suffix8862 := by decide +kernel

private theorem ok_root_10_3_5_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.r T3_10.r.r T4_3.r.l T5_5.l.l suffix8862 = some suffix8863 := by decide +kernel

private theorem ok_root_10_3_5_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.r T3_10.r.r T4_3.r.l T5_5.l.r suffix8863 = some suffix8864 := by decide +kernel

private theorem ok_root_10_3_5_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_1.r.r T3_10.r.r T4_3.r.r T5_5.l.l suffix8864 = some suffix8865 := by decide +kernel

private theorem ok_root_10_3_5_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_10.r.r.v).add T4_3.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_1.r.r T3_10.r.r T4_3.r.r T5_5.l.r suffix8865 = some suffix8866 := by decide +kernel

private theorem ok_root_10_3_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_1.r T3_10.r T4_3.r T5_5.l suffix8428 = some suffix8866 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.r T3_10.r T4_3.r T5_5.l suffix8429 = some suffix8866
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8659)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8556)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8552)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8462)
            · exact ok_root_10_3_5_b14_b0
            · exact ok_root_10_3_5_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8528)
            · exact ok_root_10_3_5_b14_b2
            · exact ok_root_10_3_5_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8553)
            · exact ok_root_10_3_5_b14_b4
            · exact ok_root_10_3_5_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8555)
            · exact ok_root_10_3_5_b14_b6
            · exact ok_root_10_3_5_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8589)
            · exact ok_root_10_3_5_b14_b8
            · exact ok_root_10_3_5_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8654)
            · exact ok_root_10_3_5_b14_b10
            · exact ok_root_10_3_5_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8656)
            · exact ok_root_10_3_5_b14_b12
            · exact ok_root_10_3_5_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8658)
            · exact ok_root_10_3_5_b14_b14
            · exact ok_root_10_3_5_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8794)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8790)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8692)
            · exact ok_root_10_3_5_b14_b16
            · exact ok_root_10_3_5_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8757)
            · exact ok_root_10_3_5_b14_b18
            · exact ok_root_10_3_5_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8791)
            · exact ok_root_10_3_5_b14_b20
            · exact ok_root_10_3_5_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8793)
            · exact ok_root_10_3_5_b14_b22
            · exact ok_root_10_3_5_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8862)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8827)
            · exact ok_root_10_3_5_b14_b24
            · exact ok_root_10_3_5_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8861)
            · exact ok_root_10_3_5_b14_b26
            · exact ok_root_10_3_5_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8863)
            · exact ok_root_10_3_5_b14_b28
            · exact ok_root_10_3_5_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8865)
            · exact ok_root_10_3_5_b14_b30
            · exact ok_root_10_3_5_b14_b31

private theorem ok_root_10_3_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_1.r T3_10.r T4_3.r T5_5.r suffix8866 = some suffix8883 := by decide +kernel

private theorem ok_root_10_3_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_1.l T3_10.l T4_3.l T5_5.l suffix8883 = some suffix8884 := by decide +kernel

private theorem ok_root_10_3_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_1.l T3_10.l T4_3.l T5_5.r suffix8884 = some suffix8884 := by decide +kernel

private theorem ok_root_10_3_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_1.l T3_10.l T4_3.r T5_5.l suffix8884 = some suffix8890 := by decide +kernel

private theorem ok_root_10_3_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_1.l T3_10.l T4_3.r T5_5.r suffix8890 = some suffix8891 := by decide +kernel

private theorem ok_root_10_3_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_1.l T3_10.r T4_3.l T5_5.l suffix8891 = some suffix8892 := by decide +kernel

private theorem ok_root_10_3_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_1.l T3_10.r T4_3.l T5_5.r suffix8892 = some suffix8892 := by decide +kernel

private theorem ok_root_10_3_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_1.l T3_10.r T4_3.r T5_5.l suffix8892 = some suffix8901 := by decide +kernel

private theorem ok_root_10_3_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_1.l T3_10.r T4_3.r T5_5.r suffix8901 = some suffix8902 := by decide +kernel

private theorem ok_root_10_3_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_1.r T3_10.l T4_3.l T5_5.l suffix8902 = some suffix8909 := by decide +kernel

private theorem ok_root_10_3_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_1.r T3_10.l T4_3.l T5_5.r suffix8909 = some suffix8909 := by decide +kernel

private theorem ok_root_10_3_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_1.r T3_10.l T4_3.r T5_5.l suffix8909 = some suffix9044 := by decide +kernel

private theorem ok_root_10_3_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_1.r T3_10.l T4_3.r T5_5.r suffix9044 = some suffix9045 := by decide +kernel

private theorem ok_root_10_3_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_1.r T3_10.r T4_3.l T5_5.l suffix9045 = some suffix9046 := by decide +kernel

private theorem ok_root_10_3_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_1.r T3_10.r T4_3.l T5_5.r suffix9046 = some suffix9047 := by decide +kernel

private theorem ok_root_10_3_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_1.r T3_10.r T4_3.r T5_5.l suffix9047 = some suffix9168 := by decide +kernel

private theorem ok_root_10_3_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_1.r T3_10.r T4_3.r T5_5.r suffix9168 = some suffix9169 := by decide +kernel

private theorem ok_root_10_3_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_10.v).add T4_3.v).add T5_5.v) T1_11 T2_1 T3_10 T4_3 T5_5 suffix7311 = some suffix9169 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_1 T3_10 T4_3 T5_5 suffix7312 = some suffix9169
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8883)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7684)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7381)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7380)
            · exact ok_root_10_3_5_b0
            · exact ok_root_10_3_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7490)
            · exact ok_root_10_3_5_b2
            · exact ok_root_10_3_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7540)
            · exact ok_root_10_3_5_b4
            · exact ok_root_10_3_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7677)
            · exact ok_root_10_3_5_b6
            · exact ok_root_10_3_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7864)
            · exact ok_root_10_3_5_b8
            · exact ok_root_10_3_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8294)
            · exact ok_root_10_3_5_b10
            · exact ok_root_10_3_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8427)
            · exact ok_root_10_3_5_b12
            · exact ok_root_10_3_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8866)
            · exact ok_root_10_3_5_b14
            · exact ok_root_10_3_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8902)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8891)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8884)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8884)
            · exact ok_root_10_3_5_b16
            · exact ok_root_10_3_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8890)
            · exact ok_root_10_3_5_b18
            · exact ok_root_10_3_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8892)
            · exact ok_root_10_3_5_b20
            · exact ok_root_10_3_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8901)
            · exact ok_root_10_3_5_b22
            · exact ok_root_10_3_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8909)
            · exact ok_root_10_3_5_b24
            · exact ok_root_10_3_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
            · exact ok_root_10_3_5_b26
            · exact ok_root_10_3_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9046)
            · exact ok_root_10_3_5_b28
            · exact ok_root_10_3_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9168)
            · exact ok_root_10_3_5_b30
            · exact ok_root_10_3_5_b31

private theorem ok_root_10_3_6 : run_root_10_3 T5_6 suffix9169 = some suffix9172 := by decide +kernel

private theorem ok_root_10_3_7 : run_root_10_3 T5_7 suffix9172 = some suffix9172 := by decide +kernel

private theorem ok_root_10_3_8 : run_root_10_3 T5_8 suffix9172 = some suffix9172 := by decide +kernel

private theorem ok_root_10_3_9 : run_root_10_3 T5_9 suffix9172 = some suffix9172 := by decide +kernel

private theorem ok_root_10_3_10 : run_root_10_3 T5_10 suffix9172 = some suffix9172 := by decide +kernel

private theorem ok_root_10_3_11 : run_root_10_3 T5_11 suffix9172 = some suffix9172 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix2609 = some suffix9172 := by
  have h12 : allH [] run_root_10_3 suffix9172 = some suffix9172 := rfl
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

private noncomputable def run_root_10_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_10.v).add T4_4.v).add v.v) T1_11 T2_1 T3_10 T4_4 v

private theorem ok_root_10_4_0 : run_root_10_4 T5_0 suffix9172 = some suffix9172 := by decide +kernel

private theorem ok_root_10_4_1 : run_root_10_4 T5_1 suffix9172 = some suffix9172 := by decide +kernel

private theorem ok_root_10_4_2 : run_root_10_4 T5_2 suffix9172 = some suffix9172 := by decide +kernel

private theorem ok_root_10_4_3 : run_root_10_4 T5_3 suffix9172 = some suffix9173 := by decide +kernel

private theorem ok_root_10_4_4 : run_root_10_4 T5_4 suffix9173 = some suffix9275 := by decide +kernel

private theorem ok_root_10_4_5 : run_root_10_4 T5_5 suffix9275 = some suffix9461 := by decide +kernel

private theorem ok_root_10_4_6 : run_root_10_4 T5_6 suffix9461 = some suffix9465 := by decide +kernel

private theorem ok_root_10_4_7 : run_root_10_4 T5_7 suffix9465 = some suffix9466 := by decide +kernel

private theorem ok_root_10_4_8 : run_root_10_4 T5_8 suffix9466 = some suffix9466 := by decide +kernel

private theorem ok_root_10_4_9 : run_root_10_4 T5_9 suffix9466 = some suffix9466 := by decide +kernel

private theorem ok_root_10_4_10 : run_root_10_4 T5_10 suffix9466 = some suffix9466 := by decide +kernel

private theorem ok_root_10_4_11 : run_root_10_4 T5_11 suffix9466 = some suffix9466 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix9172 = some suffix9466 := by
  have h12 : allH [] run_root_10_4 suffix9466 = some suffix9466 := rfl
  have h11 := prepend (f := run_root_10_4) ok_root_10_4_11 h12
  have h10 := prepend (f := run_root_10_4) ok_root_10_4_10 h11
  have h9 := prepend (f := run_root_10_4) ok_root_10_4_9 h10
  have h8 := prepend (f := run_root_10_4) ok_root_10_4_8 h9
  have h7 := prepend (f := run_root_10_4) ok_root_10_4_7 h8
  have h6 := prepend (f := run_root_10_4) ok_root_10_4_6 h7
  have h5 := prepend (f := run_root_10_4) ok_root_10_4_5 h6
  have h4 := prepend (f := run_root_10_4) ok_root_10_4_4 h5
  have h3 := prepend (f := run_root_10_4) ok_root_10_4_3 h4
  have h2 := prepend (f := run_root_10_4) ok_root_10_4_2 h3
  have h1 := prepend (f := run_root_10_4) ok_root_10_4_1 h2
  have h0 := prepend (f := run_root_10_4) ok_root_10_4_0 h1
  exact h0

private theorem ok_root_10_5 : run_root_10 T4_5 suffix9466 = some suffix9471 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix9471 = some suffix9473 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix9473 = some suffix9473 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix9473 = some suffix9473 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix9473 = some suffix9474 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix9474 = some suffix9477 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix9477 = some suffix9479 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix2555 = some suffix9479 := by
  have h12 : allH [] run_root_10 suffix9479 = some suffix9479 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix9479 = some suffix9525 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_1.v) T1_11 T2_1 L3 L4 L5 suffix0 = some suffix9525 := by
  have h12 : allH [] run_root suffix9525 = some suffix9525 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_1 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_01

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_11_1 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_1 L3 L4 L5 hs_11_1 = true := by
  rw [Replay11_01.original]
  exact Replay11_01.checked
#print axioms sub2_11_1
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_11_1 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
