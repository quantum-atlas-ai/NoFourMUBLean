import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell03_09
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_9.v).add v.v) T1_3 T2_9 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix2 = some suffix3 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix3 = some suffix13 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix13 = some suffix142 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix142 = some suffix245 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix245 = some suffix263 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix263 = some suffix286 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix286 = some suffix325 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_9.v).add T3_8.v).add v.v) T1_3 T2_9 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix325 = some suffix333 := by decide +kernel

private noncomputable def run_root_8_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_8.v).add T4_1.v).add v.v) T1_3 T2_9 T3_8 T4_1 v

private theorem ok_root_8_1_0 : run_root_8_1 T5_0 suffix333 = some suffix334 := by decide +kernel

private theorem ok_root_8_1_1 : run_root_8_1 T5_1 suffix334 = some suffix401 := by decide +kernel

private theorem ok_root_8_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.l T3_8.l T4_1.l T5_2.l suffix402 = some suffix406 := by decide +kernel

private theorem ok_root_8_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.l T3_8.l T4_1.l T5_2.r suffix406 = some suffix406 := by decide +kernel

private theorem ok_root_8_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.l T3_8.l T4_1.r T5_2.l suffix406 = some suffix407 := by decide +kernel

private theorem ok_root_8_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.l T3_8.l T4_1.r T5_2.r suffix407 = some suffix408 := by decide +kernel

private theorem ok_root_8_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.l T3_8.r T4_1.l T5_2.l suffix408 = some suffix411 := by decide +kernel

private theorem ok_root_8_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.l T3_8.r T4_1.l T5_2.r suffix411 = some suffix411 := by decide +kernel

private theorem ok_root_8_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.l T3_8.r T4_1.r T5_2.l suffix411 = some suffix412 := by decide +kernel

private theorem ok_root_8_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.l T3_8.r T4_1.r T5_2.r suffix412 = some suffix413 := by decide +kernel

private theorem ok_root_8_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.r T3_8.l T4_1.l T5_2.l suffix413 = some suffix582 := by decide +kernel

private theorem ok_root_8_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.r T3_8.l T4_1.l T5_2.r suffix582 = some suffix616 := by decide +kernel

private theorem ok_root_8_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.r T3_8.l T4_1.r T5_2.l suffix616 = some suffix778 := by decide +kernel

private theorem ok_root_8_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.r T3_8.l T4_1.r T5_2.r suffix778 = some suffix849 := by decide +kernel

private theorem ok_root_8_1_2_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.l suffix850 = some suffix852 := by decide +kernel

private theorem ok_root_8_1_2_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.r suffix852 = some suffix853 := by decide +kernel

private theorem ok_root_8_1_2_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.l suffix853 = some suffix870 := by decide +kernel

private theorem ok_root_8_1_2_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.r suffix870 = some suffix895 := by decide +kernel

private theorem ok_root_8_1_2_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.l suffix895 = some suffix896 := by decide +kernel

private theorem ok_root_8_1_2_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.r suffix896 = some suffix897 := by decide +kernel

private theorem ok_root_8_1_2_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.l suffix897 = some suffix903 := by decide +kernel

private theorem ok_root_8_1_2_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.r suffix903 = some suffix917 := by decide +kernel

private theorem ok_root_8_1_2_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.l suffix917 = some suffix932 := by decide +kernel

private theorem ok_root_8_1_2_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.r suffix932 = some suffix957 := by decide +kernel

private theorem ok_root_8_1_2_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.l suffix957 = some suffix990 := by decide +kernel

private theorem ok_root_8_1_2_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.r suffix990 = some suffix1023 := by decide +kernel

private theorem ok_root_8_1_2_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.l suffix1023 = some suffix1028 := by decide +kernel

private theorem ok_root_8_1_2_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.r suffix1028 = some suffix1044 := by decide +kernel

private theorem ok_root_8_1_2_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.l suffix1044 = some suffix1071 := by decide +kernel

private theorem ok_root_8_1_2_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.r suffix1071 = some suffix1104 := by decide +kernel

private theorem ok_root_8_1_2_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.l suffix1104 = some suffix1104 := by decide +kernel

private theorem ok_root_8_1_2_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.r suffix1104 = some suffix1104 := by decide +kernel

private theorem ok_root_8_1_2_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.l suffix1104 = some suffix1105 := by decide +kernel

private theorem ok_root_8_1_2_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.r suffix1105 = some suffix1106 := by decide +kernel

private theorem ok_root_8_1_2_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.l suffix1106 = some suffix1106 := by decide +kernel

private theorem ok_root_8_1_2_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.r suffix1106 = some suffix1106 := by decide +kernel

private theorem ok_root_8_1_2_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.l suffix1106 = some suffix1107 := by decide +kernel

private theorem ok_root_8_1_2_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.r suffix1107 = some suffix1108 := by decide +kernel

private theorem ok_root_8_1_2_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.l suffix1108 = some suffix1109 := by decide +kernel

private theorem ok_root_8_1_2_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.r suffix1109 = some suffix1110 := by decide +kernel

private theorem ok_root_8_1_2_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.l suffix1110 = some suffix1127 := by decide +kernel

private theorem ok_root_8_1_2_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.r suffix1127 = some suffix1154 := by decide +kernel

private theorem ok_root_8_1_2_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.l suffix1154 = some suffix1155 := by decide +kernel

private theorem ok_root_8_1_2_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.r suffix1155 = some suffix1156 := by decide +kernel

private theorem ok_root_8_1_2_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.l suffix1156 = some suffix1157 := by decide +kernel

private theorem ok_root_8_1_2_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.r suffix1157 = some suffix1177 := by decide +kernel

private theorem ok_root_8_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.r T3_8.r T4_1.l T5_2.l suffix849 = some suffix1177 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_8.r T4_1.l T5_2.l suffix850 = some suffix1177
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
            · exact ok_root_8_1_2_b12_b0
            · exact ok_root_8_1_2_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix870)
            · exact ok_root_8_1_2_b12_b2
            · exact ok_root_8_1_2_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
            · exact ok_root_8_1_2_b12_b4
            · exact ok_root_8_1_2_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix903)
            · exact ok_root_8_1_2_b12_b6
            · exact ok_root_8_1_2_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1023)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
            · exact ok_root_8_1_2_b12_b8
            · exact ok_root_8_1_2_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
            · exact ok_root_8_1_2_b12_b10
            · exact ok_root_8_1_2_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1028)
            · exact ok_root_8_1_2_b12_b12
            · exact ok_root_8_1_2_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_8_1_2_b12_b14
            · exact ok_root_8_1_2_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
            · exact ok_root_8_1_2_b12_b16
            · exact ok_root_8_1_2_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
            · exact ok_root_8_1_2_b12_b18
            · exact ok_root_8_1_2_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_8_1_2_b12_b20
            · exact ok_root_8_1_2_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
            · exact ok_root_8_1_2_b12_b22
            · exact ok_root_8_1_2_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
            · exact ok_root_8_1_2_b12_b24
            · exact ok_root_8_1_2_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
            · exact ok_root_8_1_2_b12_b26
            · exact ok_root_8_1_2_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
            · exact ok_root_8_1_2_b12_b28
            · exact ok_root_8_1_2_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1157)
            · exact ok_root_8_1_2_b12_b30
            · exact ok_root_8_1_2_b12_b31

private theorem ok_root_8_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.r T3_8.r T4_1.l T5_2.r suffix1177 = some suffix1331 := by decide +kernel

private theorem ok_root_8_1_2_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_2.l.l suffix1332 = some suffix1357 := by decide +kernel

private theorem ok_root_8_1_2_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_2.l.r suffix1357 = some suffix1388 := by decide +kernel

private theorem ok_root_8_1_2_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_2.l.l suffix1388 = some suffix1389 := by decide +kernel

private theorem ok_root_8_1_2_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_2.l.r suffix1389 = some suffix1390 := by decide +kernel

private theorem ok_root_8_1_2_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_2.l.l suffix1390 = some suffix1391 := by decide +kernel

private theorem ok_root_8_1_2_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_2.l.r suffix1391 = some suffix1392 := by decide +kernel

private theorem ok_root_8_1_2_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_2.l.l suffix1392 = some suffix1393 := by decide +kernel

private theorem ok_root_8_1_2_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_2.l.r suffix1393 = some suffix1394 := by decide +kernel

private theorem ok_root_8_1_2_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_2.l.l suffix1394 = some suffix1427 := by decide +kernel

private theorem ok_root_8_1_2_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_2.l.r suffix1427 = some suffix1460 := by decide +kernel

private theorem ok_root_8_1_2_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_2.l.l suffix1460 = some suffix1461 := by decide +kernel

private theorem ok_root_8_1_2_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_2.l.r suffix1461 = some suffix1494 := by decide +kernel

private theorem ok_root_8_1_2_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_2.l.l suffix1494 = some suffix1525 := by decide +kernel

private theorem ok_root_8_1_2_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_2.l.r suffix1525 = some suffix1558 := by decide +kernel

private theorem ok_root_8_1_2_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_2.l.l suffix1558 = some suffix1559 := by decide +kernel

private theorem ok_root_8_1_2_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_2.l.r suffix1559 = some suffix1590 := by decide +kernel

private theorem ok_root_8_1_2_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_2.l.l suffix1590 = some suffix1591 := by decide +kernel

private theorem ok_root_8_1_2_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_2.l.r suffix1591 = some suffix1592 := by decide +kernel

private theorem ok_root_8_1_2_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_2.l.l suffix1592 = some suffix1593 := by decide +kernel

private theorem ok_root_8_1_2_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_2.l.r suffix1593 = some suffix1594 := by decide +kernel

private theorem ok_root_8_1_2_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_2.l.l suffix1594 = some suffix1595 := by decide +kernel

private theorem ok_root_8_1_2_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_2.l.r suffix1595 = some suffix1596 := by decide +kernel

private theorem ok_root_8_1_2_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_2.l.l suffix1596 = some suffix1597 := by decide +kernel

private theorem ok_root_8_1_2_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_2.l.r suffix1597 = some suffix1598 := by decide +kernel

private theorem ok_root_8_1_2_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_2.l.l suffix1598 = some suffix1631 := by decide +kernel

private theorem ok_root_8_1_2_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_2.l.r suffix1631 = some suffix1664 := by decide +kernel

private theorem ok_root_8_1_2_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_2.l.l suffix1664 = some suffix1665 := by decide +kernel

private theorem ok_root_8_1_2_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_2.l.r suffix1665 = some suffix1698 := by decide +kernel

private theorem ok_root_8_1_2_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_2.l.l suffix1698 = some suffix1727 := by decide +kernel

private theorem ok_root_8_1_2_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_2.l.r suffix1727 = some suffix1760 := by decide +kernel

private theorem ok_root_8_1_2_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_2.l.l suffix1760 = some suffix1761 := by decide +kernel

private theorem ok_root_8_1_2_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_2.l.r suffix1761 = some suffix1794 := by decide +kernel

private theorem ok_root_8_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.r T3_8.r T4_1.r T5_2.l suffix1331 = some suffix1794 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_8.r T4_1.r T5_2.l suffix1332 = some suffix1794
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1590)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1394)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
            · exact ok_root_8_1_2_b14_b0
            · exact ok_root_8_1_2_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1389)
            · exact ok_root_8_1_2_b14_b2
            · exact ok_root_8_1_2_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1391)
            · exact ok_root_8_1_2_b14_b4
            · exact ok_root_8_1_2_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_8_1_2_b14_b6
            · exact ok_root_8_1_2_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1494)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
            · exact ok_root_8_1_2_b14_b8
            · exact ok_root_8_1_2_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1461)
            · exact ok_root_8_1_2_b14_b10
            · exact ok_root_8_1_2_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1525)
            · exact ok_root_8_1_2_b14_b12
            · exact ok_root_8_1_2_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1559)
            · exact ok_root_8_1_2_b14_b14
            · exact ok_root_8_1_2_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1594)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1591)
            · exact ok_root_8_1_2_b14_b16
            · exact ok_root_8_1_2_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1593)
            · exact ok_root_8_1_2_b14_b18
            · exact ok_root_8_1_2_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1595)
            · exact ok_root_8_1_2_b14_b20
            · exact ok_root_8_1_2_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
            · exact ok_root_8_1_2_b14_b22
            · exact ok_root_8_1_2_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1631)
            · exact ok_root_8_1_2_b14_b24
            · exact ok_root_8_1_2_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
            · exact ok_root_8_1_2_b14_b26
            · exact ok_root_8_1_2_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
            · exact ok_root_8_1_2_b14_b28
            · exact ok_root_8_1_2_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
            · exact ok_root_8_1_2_b14_b30
            · exact ok_root_8_1_2_b14_b31

private theorem ok_root_8_1_2_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_2.r.l suffix1795 = some suffix1796 := by decide +kernel

private theorem ok_root_8_1_2_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_2.r.r suffix1796 = some suffix1797 := by decide +kernel

private theorem ok_root_8_1_2_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_2.r.l suffix1797 = some suffix1798 := by decide +kernel

private theorem ok_root_8_1_2_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_2.r.r suffix1798 = some suffix1798 := by decide +kernel

private theorem ok_root_8_1_2_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_2.r.l suffix1798 = some suffix1799 := by decide +kernel

private theorem ok_root_8_1_2_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_2.r.r suffix1799 = some suffix1800 := by decide +kernel

private theorem ok_root_8_1_2_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_2.r.l suffix1800 = some suffix1801 := by decide +kernel

private theorem ok_root_8_1_2_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_2.r.r suffix1801 = some suffix1801 := by decide +kernel

private theorem ok_root_8_1_2_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_2.r.l suffix1801 = some suffix1834 := by decide +kernel

private theorem ok_root_8_1_2_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_2.r.r suffix1834 = some suffix1835 := by decide +kernel

private theorem ok_root_8_1_2_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_2.r.l suffix1835 = some suffix1866 := by decide +kernel

private theorem ok_root_8_1_2_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_2.r.r suffix1866 = some suffix1867 := by decide +kernel

private theorem ok_root_8_1_2_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_2.r.l suffix1867 = some suffix1900 := by decide +kernel

private theorem ok_root_8_1_2_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_2.r.r suffix1900 = some suffix1901 := by decide +kernel

private theorem ok_root_8_1_2_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_2.r.l suffix1901 = some suffix1934 := by decide +kernel

private theorem ok_root_8_1_2_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_2.r.r suffix1934 = some suffix1935 := by decide +kernel

private theorem ok_root_8_1_2_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_2.r.l suffix1935 = some suffix1936 := by decide +kernel

private theorem ok_root_8_1_2_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_2.r.r suffix1936 = some suffix1936 := by decide +kernel

private theorem ok_root_8_1_2_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_2.r.l suffix1936 = some suffix1937 := by decide +kernel

private theorem ok_root_8_1_2_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_2.r.r suffix1937 = some suffix1937 := by decide +kernel

private theorem ok_root_8_1_2_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_2.r.l suffix1937 = some suffix1938 := by decide +kernel

private theorem ok_root_8_1_2_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_2.r.r suffix1938 = some suffix1938 := by decide +kernel

private theorem ok_root_8_1_2_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_2.r.l suffix1938 = some suffix1939 := by decide +kernel

private theorem ok_root_8_1_2_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_2.r.r suffix1939 = some suffix1939 := by decide +kernel

private theorem ok_root_8_1_2_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_2.r.l suffix1939 = some suffix1970 := by decide +kernel

private theorem ok_root_8_1_2_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_2.r.r suffix1970 = some suffix1971 := by decide +kernel

private theorem ok_root_8_1_2_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_2.r.l suffix1971 = some suffix1996 := by decide +kernel

private theorem ok_root_8_1_2_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_2.r.r suffix1996 = some suffix1997 := by decide +kernel

private theorem ok_root_8_1_2_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_2.r.l suffix1997 = some suffix2030 := by decide +kernel

private theorem ok_root_8_1_2_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_2.r.r suffix2030 = some suffix2031 := by decide +kernel

private theorem ok_root_8_1_2_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_2.r.l suffix2031 = some suffix2064 := by decide +kernel

private theorem ok_root_8_1_2_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_2.r.r suffix2064 = some suffix2065 := by decide +kernel

private theorem ok_root_8_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.r T3_8.r T4_1.r T5_2.r suffix1794 = some suffix2065 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_8.r T4_1.r T5_2.r suffix1795 = some suffix2065
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1796)
            · exact ok_root_8_1_2_b15_b0
            · exact ok_root_8_1_2_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
            · exact ok_root_8_1_2_b15_b2
            · exact ok_root_8_1_2_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
            · exact ok_root_8_1_2_b15_b4
            · exact ok_root_8_1_2_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
            · exact ok_root_8_1_2_b15_b6
            · exact ok_root_8_1_2_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1834)
            · exact ok_root_8_1_2_b15_b8
            · exact ok_root_8_1_2_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
            · exact ok_root_8_1_2_b15_b10
            · exact ok_root_8_1_2_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
            · exact ok_root_8_1_2_b15_b12
            · exact ok_root_8_1_2_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
            · exact ok_root_8_1_2_b15_b14
            · exact ok_root_8_1_2_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1939)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1937)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1936)
            · exact ok_root_8_1_2_b15_b16
            · exact ok_root_8_1_2_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1937)
            · exact ok_root_8_1_2_b15_b18
            · exact ok_root_8_1_2_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1938)
            · exact ok_root_8_1_2_b15_b20
            · exact ok_root_8_1_2_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1939)
            · exact ok_root_8_1_2_b15_b22
            · exact ok_root_8_1_2_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1970)
            · exact ok_root_8_1_2_b15_b24
            · exact ok_root_8_1_2_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1996)
            · exact ok_root_8_1_2_b15_b26
            · exact ok_root_8_1_2_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_8_1_2_b15_b28
            · exact ok_root_8_1_2_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2064)
            · exact ok_root_8_1_2_b15_b30
            · exact ok_root_8_1_2_b15_b31

private theorem ok_root_8_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.l T3_8.l T4_1.l T5_2.l suffix2065 = some suffix2065 := by decide +kernel

private theorem ok_root_8_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.l T3_8.l T4_1.l T5_2.r suffix2065 = some suffix2065 := by decide +kernel

private theorem ok_root_8_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.l T3_8.l T4_1.r T5_2.l suffix2065 = some suffix2065 := by decide +kernel

private theorem ok_root_8_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.l T3_8.l T4_1.r T5_2.r suffix2065 = some suffix2065 := by decide +kernel

private theorem ok_root_8_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.l T3_8.r T4_1.l T5_2.l suffix2065 = some suffix2065 := by decide +kernel

private theorem ok_root_8_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.l T3_8.r T4_1.l T5_2.r suffix2065 = some suffix2065 := by decide +kernel

private theorem ok_root_8_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.l T3_8.r T4_1.r T5_2.l suffix2065 = some suffix2066 := by decide +kernel

private theorem ok_root_8_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.l T3_8.r T4_1.r T5_2.r suffix2066 = some suffix2066 := by decide +kernel

private theorem ok_root_8_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.r T3_8.l T4_1.l T5_2.l suffix2066 = some suffix2067 := by decide +kernel

private theorem ok_root_8_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.r T3_8.l T4_1.l T5_2.r suffix2067 = some suffix2067 := by decide +kernel

private theorem ok_root_8_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.r T3_8.l T4_1.r T5_2.l suffix2067 = some suffix2072 := by decide +kernel

private theorem ok_root_8_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.r T3_8.l T4_1.r T5_2.r suffix2072 = some suffix2074 := by decide +kernel

private theorem ok_root_8_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.r T3_8.r T4_1.l T5_2.l suffix2074 = some suffix2079 := by decide +kernel

private theorem ok_root_8_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.r T3_8.r T4_1.l T5_2.r suffix2079 = some suffix2080 := by decide +kernel

private theorem ok_root_8_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.r T3_8.r T4_1.r T5_2.l suffix2080 = some suffix2118 := by decide +kernel

private theorem ok_root_8_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.r T3_8.r T4_1.r T5_2.r suffix2118 = some suffix2130 := by decide +kernel

private theorem ok_root_8_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_8.v).add T4_1.v).add T5_2.v) T1_3 T2_9 T3_8 T4_1 T5_2 suffix401 = some suffix2130 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_9 T3_8 T4_1 T5_2 suffix402 = some suffix2130
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix413)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
            · exact ok_root_8_1_2_b0
            · exact ok_root_8_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_8_1_2_b2
            · exact ok_root_8_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix411)
            · exact ok_root_8_1_2_b4
            · exact ok_root_8_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix412)
            · exact ok_root_8_1_2_b6
            · exact ok_root_8_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix849)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix582)
            · exact ok_root_8_1_2_b8
            · exact ok_root_8_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
            · exact ok_root_8_1_2_b10
            · exact ok_root_8_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
            · exact ok_root_8_1_2_b12
            · exact ok_root_8_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
            · exact ok_root_8_1_2_b14
            · exact ok_root_8_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
            · exact ok_root_8_1_2_b16
            · exact ok_root_8_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
            · exact ok_root_8_1_2_b18
            · exact ok_root_8_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
            · exact ok_root_8_1_2_b20
            · exact ok_root_8_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
            · exact ok_root_8_1_2_b22
            · exact ok_root_8_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2074)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
            · exact ok_root_8_1_2_b24
            · exact ok_root_8_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2072)
            · exact ok_root_8_1_2_b26
            · exact ok_root_8_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2079)
            · exact ok_root_8_1_2_b28
            · exact ok_root_8_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
            · exact ok_root_8_1_2_b30
            · exact ok_root_8_1_2_b31

private theorem ok_root_8_1_3 : run_root_8_1 T5_3 suffix2130 = some suffix2135 := by decide +kernel

private theorem ok_root_8_1_4 : run_root_8_1 T5_4 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_8_1_5 : run_root_8_1 T5_5 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_8_1_6 : run_root_8_1 T5_6 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_8_1_7 : run_root_8_1 T5_7 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_8_1_8 : run_root_8_1 T5_8 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_8_1_9 : run_root_8_1 T5_9 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_8_1_10 : run_root_8_1 T5_10 suffix2135 = some suffix2136 := by decide +kernel

private theorem ok_root_8_1_11 : run_root_8_1 T5_11 suffix2136 = some suffix2137 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix333 = some suffix2137 := by
  have h12 : allH [] run_root_8_1 suffix2137 = some suffix2137 := rfl
  have h11 := prepend (f := run_root_8_1) ok_root_8_1_11 h12
  have h10 := prepend (f := run_root_8_1) ok_root_8_1_10 h11
  have h9 := prepend (f := run_root_8_1) ok_root_8_1_9 h10
  have h8 := prepend (f := run_root_8_1) ok_root_8_1_8 h9
  have h7 := prepend (f := run_root_8_1) ok_root_8_1_7 h8
  have h6 := prepend (f := run_root_8_1) ok_root_8_1_6 h7
  have h5 := prepend (f := run_root_8_1) ok_root_8_1_5 h6
  have h4 := prepend (f := run_root_8_1) ok_root_8_1_4 h5
  have h3 := prepend (f := run_root_8_1) ok_root_8_1_3 h4
  have h2 := prepend (f := run_root_8_1) ok_root_8_1_2 h3
  have h1 := prepend (f := run_root_8_1) ok_root_8_1_1 h2
  have h0 := prepend (f := run_root_8_1) ok_root_8_1_0 h1
  exact h0

private theorem ok_root_8_2 : run_root_8 T4_2 suffix2137 = some suffix2177 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix2177 = some suffix2177 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix2177 = some suffix2177 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix2177 = some suffix2177 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix2177 = some suffix2178 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix2178 = some suffix2181 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix2181 = some suffix2181 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix2181 = some suffix2182 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix2182 = some suffix2184 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix2184 = some suffix2186 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix325 = some suffix2186 := by
  have h12 : allH [] run_root_8 suffix2186 = some suffix2186 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_9.v).add T3_9.v).add v.v) T1_3 T2_9 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix2186 = some suffix2188 := by decide +kernel

private noncomputable def run_root_9_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_9.v).add T4_1.v).add v.v) T1_3 T2_9 T3_9 T4_1 v

private theorem ok_root_9_1_0 : run_root_9_1 T5_0 suffix2188 = some suffix2188 := by decide +kernel

private theorem ok_root_9_1_1 : run_root_9_1 T5_1 suffix2188 = some suffix2192 := by decide +kernel

private theorem ok_root_9_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.l T3_9.l T4_1.l T5_2.l suffix2193 = some suffix2193 := by decide +kernel

private theorem ok_root_9_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.l T3_9.l T4_1.l T5_2.r suffix2193 = some suffix2193 := by decide +kernel

private theorem ok_root_9_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.l T3_9.l T4_1.r T5_2.l suffix2193 = some suffix2194 := by decide +kernel

private theorem ok_root_9_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.l T3_9.l T4_1.r T5_2.r suffix2194 = some suffix2194 := by decide +kernel

private theorem ok_root_9_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.l T3_9.r T4_1.l T5_2.l suffix2194 = some suffix2194 := by decide +kernel

private theorem ok_root_9_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.l T3_9.r T4_1.l T5_2.r suffix2194 = some suffix2194 := by decide +kernel

private theorem ok_root_9_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.l T3_9.r T4_1.r T5_2.l suffix2194 = some suffix2194 := by decide +kernel

private theorem ok_root_9_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.l T3_9.r T4_1.r T5_2.r suffix2194 = some suffix2194 := by decide +kernel

private theorem ok_root_9_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.r T3_9.l T4_1.l T5_2.l suffix2194 = some suffix2239 := by decide +kernel

private theorem ok_root_9_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.r T3_9.l T4_1.l T5_2.r suffix2239 = some suffix2275 := by decide +kernel

private theorem ok_root_9_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.r T3_9.l T4_1.r T5_2.l suffix2275 = some suffix2404 := by decide +kernel

private theorem ok_root_9_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.r T3_9.l T4_1.r T5_2.r suffix2404 = some suffix2548 := by decide +kernel

private theorem ok_root_9_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.r T3_9.r T4_1.l T5_2.l suffix2548 = some suffix2548 := by decide +kernel

private theorem ok_root_9_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.r T3_9.r T4_1.l T5_2.r suffix2548 = some suffix2549 := by decide +kernel

private theorem ok_root_9_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.r T3_9.r T4_1.r T5_2.l suffix2549 = some suffix2550 := by decide +kernel

private theorem ok_root_9_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.r T3_9.r T4_1.r T5_2.r suffix2550 = some suffix2551 := by decide +kernel

private theorem ok_root_9_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.l T3_9.l T4_1.l T5_2.l suffix2551 = some suffix2551 := by decide +kernel

private theorem ok_root_9_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.l T3_9.l T4_1.l T5_2.r suffix2551 = some suffix2551 := by decide +kernel

private theorem ok_root_9_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.l T3_9.l T4_1.r T5_2.l suffix2551 = some suffix2551 := by decide +kernel

private theorem ok_root_9_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.l T3_9.l T4_1.r T5_2.r suffix2551 = some suffix2551 := by decide +kernel

private theorem ok_root_9_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.l T3_9.r T4_1.l T5_2.l suffix2551 = some suffix2551 := by decide +kernel

private theorem ok_root_9_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.l T3_9.r T4_1.l T5_2.r suffix2551 = some suffix2551 := by decide +kernel

private theorem ok_root_9_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.l T3_9.r T4_1.r T5_2.l suffix2551 = some suffix2551 := by decide +kernel

private theorem ok_root_9_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.l T3_9.r T4_1.r T5_2.r suffix2551 = some suffix2551 := by decide +kernel

private theorem ok_root_9_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.r T3_9.l T4_1.l T5_2.l suffix2551 = some suffix2553 := by decide +kernel

private theorem ok_root_9_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.r T3_9.l T4_1.l T5_2.r suffix2553 = some suffix2554 := by decide +kernel

private theorem ok_root_9_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.r T3_9.l T4_1.r T5_2.l suffix2554 = some suffix2568 := by decide +kernel

private theorem ok_root_9_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.r T3_9.l T4_1.r T5_2.r suffix2568 = some suffix2583 := by decide +kernel

private theorem ok_root_9_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.r T3_9.r T4_1.l T5_2.l suffix2583 = some suffix2583 := by decide +kernel

private theorem ok_root_9_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.r T3_9.r T4_1.l T5_2.r suffix2583 = some suffix2583 := by decide +kernel

private theorem ok_root_9_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.r T3_9.r T4_1.r T5_2.l suffix2583 = some suffix2584 := by decide +kernel

private theorem ok_root_9_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.r T3_9.r T4_1.r T5_2.r suffix2584 = some suffix2585 := by decide +kernel

private theorem ok_root_9_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_9.v).add T4_1.v).add T5_2.v) T1_3 T2_9 T3_9 T4_1 T5_2 suffix2192 = some suffix2585 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_9 T3_9 T4_1 T5_2 suffix2193 = some suffix2585
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
            · exact ok_root_9_1_2_b0
            · exact ok_root_9_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_9_1_2_b2
            · exact ok_root_9_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_9_1_2_b4
            · exact ok_root_9_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_9_1_2_b6
            · exact ok_root_9_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_9_1_2_b8
            · exact ok_root_9_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2404)
            · exact ok_root_9_1_2_b10
            · exact ok_root_9_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2548)
            · exact ok_root_9_1_2_b12
            · exact ok_root_9_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2550)
            · exact ok_root_9_1_2_b14
            · exact ok_root_9_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
            · exact ok_root_9_1_2_b16
            · exact ok_root_9_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
            · exact ok_root_9_1_2_b18
            · exact ok_root_9_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
            · exact ok_root_9_1_2_b20
            · exact ok_root_9_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
            · exact ok_root_9_1_2_b22
            · exact ok_root_9_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
            · exact ok_root_9_1_2_b24
            · exact ok_root_9_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2568)
            · exact ok_root_9_1_2_b26
            · exact ok_root_9_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
            · exact ok_root_9_1_2_b28
            · exact ok_root_9_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2584)
            · exact ok_root_9_1_2_b30
            · exact ok_root_9_1_2_b31

private theorem ok_root_9_1_3 : run_root_9_1 T5_3 suffix2585 = some suffix2590 := by decide +kernel

private theorem ok_root_9_1_4 : run_root_9_1 T5_4 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_9_1_5 : run_root_9_1 T5_5 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_9_1_6 : run_root_9_1 T5_6 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_9_1_7 : run_root_9_1 T5_7 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_9_1_8 : run_root_9_1 T5_8 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_9_1_9 : run_root_9_1 T5_9 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_9_1_10 : run_root_9_1 T5_10 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_9_1_11 : run_root_9_1 T5_11 suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix2188 = some suffix2590 := by
  have h12 : allH [] run_root_9_1 suffix2590 = some suffix2590 := rfl
  have h11 := prepend (f := run_root_9_1) ok_root_9_1_11 h12
  have h10 := prepend (f := run_root_9_1) ok_root_9_1_10 h11
  have h9 := prepend (f := run_root_9_1) ok_root_9_1_9 h10
  have h8 := prepend (f := run_root_9_1) ok_root_9_1_8 h9
  have h7 := prepend (f := run_root_9_1) ok_root_9_1_7 h8
  have h6 := prepend (f := run_root_9_1) ok_root_9_1_6 h7
  have h5 := prepend (f := run_root_9_1) ok_root_9_1_5 h6
  have h4 := prepend (f := run_root_9_1) ok_root_9_1_4 h5
  have h3 := prepend (f := run_root_9_1) ok_root_9_1_3 h4
  have h2 := prepend (f := run_root_9_1) ok_root_9_1_2 h3
  have h1 := prepend (f := run_root_9_1) ok_root_9_1_1 h2
  have h0 := prepend (f := run_root_9_1) ok_root_9_1_0 h1
  exact h0

private theorem ok_root_9_2 : run_root_9 T4_2 suffix2590 = some suffix2628 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix2628 = some suffix2629 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix2629 = some suffix2629 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix2629 = some suffix2629 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix2629 = some suffix2636 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix2636 = some suffix2747 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix2747 = some suffix2756 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix2756 = some suffix2756 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix2756 = some suffix2757 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix2757 = some suffix2758 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix2186 = some suffix2758 := by
  have h12 : allH [] run_root_9 suffix2758 = some suffix2758 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_9.v).add T3_10.v).add v.v) T1_3 T2_9 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix2758 = some suffix2758 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix2758 = some suffix2759 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix2759 = some suffix2762 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix2762 = some suffix2764 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix2764 = some suffix2765 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix2765 = some suffix2767 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix2767 = some suffix2818 := by decide +kernel

private noncomputable def run_root_10_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_10.v).add T4_7.v).add v.v) T1_3 T2_9 T3_10 T4_7 v

private theorem ok_root_10_7_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_9.l T3_10.l T4_7.l T5_0.l suffix2819 = some suffix2935 := by decide +kernel

private theorem ok_root_10_7_0_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.l suffix2936 = some suffix2937 := by decide +kernel

private theorem ok_root_10_7_0_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.r suffix2937 = some suffix2938 := by decide +kernel

private theorem ok_root_10_7_0_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.l suffix2938 = some suffix2951 := by decide +kernel

private theorem ok_root_10_7_0_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.r suffix2951 = some suffix2952 := by decide +kernel

private theorem ok_root_10_7_0_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.l suffix2952 = some suffix2953 := by decide +kernel

private theorem ok_root_10_7_0_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.r suffix2953 = some suffix2954 := by decide +kernel

private theorem ok_root_10_7_0_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.l suffix2954 = some suffix2975 := by decide +kernel

private theorem ok_root_10_7_0_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.r suffix2975 = some suffix2999 := by decide +kernel

private theorem ok_root_10_7_0_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.l suffix2999 = some suffix3000 := by decide +kernel

private theorem ok_root_10_7_0_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.r suffix3000 = some suffix3001 := by decide +kernel

private theorem ok_root_10_7_0_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.l suffix3001 = some suffix3034 := by decide +kernel

private theorem ok_root_10_7_0_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.r suffix3034 = some suffix3066 := by decide +kernel

private theorem ok_root_10_7_0_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.l suffix3066 = some suffix3099 := by decide +kernel

private theorem ok_root_10_7_0_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.r suffix3099 = some suffix3126 := by decide +kernel

private theorem ok_root_10_7_0_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.l suffix3126 = some suffix3159 := by decide +kernel

private theorem ok_root_10_7_0_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.r suffix3159 = some suffix3192 := by decide +kernel

private theorem ok_root_10_7_0_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.l suffix3192 = some suffix3193 := by decide +kernel

private theorem ok_root_10_7_0_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.r suffix3193 = some suffix3193 := by decide +kernel

private theorem ok_root_10_7_0_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.l suffix3193 = some suffix3194 := by decide +kernel

private theorem ok_root_10_7_0_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.r suffix3194 = some suffix3195 := by decide +kernel

private theorem ok_root_10_7_0_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.l suffix3195 = some suffix3196 := by decide +kernel

private theorem ok_root_10_7_0_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.r suffix3196 = some suffix3197 := by decide +kernel

private theorem ok_root_10_7_0_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.l suffix3197 = some suffix3198 := by decide +kernel

private theorem ok_root_10_7_0_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.r suffix3198 = some suffix3199 := by decide +kernel

private theorem ok_root_10_7_0_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.l suffix3199 = some suffix3200 := by decide +kernel

private theorem ok_root_10_7_0_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.r suffix3200 = some suffix3201 := by decide +kernel

private theorem ok_root_10_7_0_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.l suffix3201 = some suffix3202 := by decide +kernel

private theorem ok_root_10_7_0_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.r suffix3202 = some suffix3203 := by decide +kernel

private theorem ok_root_10_7_0_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.l suffix3203 = some suffix3204 := by decide +kernel

private theorem ok_root_10_7_0_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.r suffix3204 = some suffix3205 := by decide +kernel

private theorem ok_root_10_7_0_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.l suffix3205 = some suffix3228 := by decide +kernel

private theorem ok_root_10_7_0_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.r suffix3228 = some suffix3257 := by decide +kernel

private theorem ok_root_10_7_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_3.l T2_9.l T3_10.l T4_7.l T5_0.r suffix2935 = some suffix3257 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.l T3_10.l T4_7.l T5_0.r suffix2936 = some suffix3257
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3192)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2937)
            · exact ok_root_10_7_0_b1_b0
            · exact ok_root_10_7_0_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
            · exact ok_root_10_7_0_b1_b2
            · exact ok_root_10_7_0_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
            · exact ok_root_10_7_0_b1_b4
            · exact ok_root_10_7_0_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2975)
            · exact ok_root_10_7_0_b1_b6
            · exact ok_root_10_7_0_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3000)
            · exact ok_root_10_7_0_b1_b8
            · exact ok_root_10_7_0_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
            · exact ok_root_10_7_0_b1_b10
            · exact ok_root_10_7_0_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3099)
            · exact ok_root_10_7_0_b1_b12
            · exact ok_root_10_7_0_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
            · exact ok_root_10_7_0_b1_b14
            · exact ok_root_10_7_0_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3199)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3195)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
            · exact ok_root_10_7_0_b1_b16
            · exact ok_root_10_7_0_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
            · exact ok_root_10_7_0_b1_b18
            · exact ok_root_10_7_0_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3196)
            · exact ok_root_10_7_0_b1_b20
            · exact ok_root_10_7_0_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3198)
            · exact ok_root_10_7_0_b1_b22
            · exact ok_root_10_7_0_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3203)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3200)
            · exact ok_root_10_7_0_b1_b24
            · exact ok_root_10_7_0_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3202)
            · exact ok_root_10_7_0_b1_b26
            · exact ok_root_10_7_0_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3204)
            · exact ok_root_10_7_0_b1_b28
            · exact ok_root_10_7_0_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
            · exact ok_root_10_7_0_b1_b30
            · exact ok_root_10_7_0_b1_b31

private theorem ok_root_10_7_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_9.l T3_10.l T4_7.r T5_0.l suffix3257 = some suffix3294 := by decide +kernel

private theorem ok_root_10_7_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_3.l T2_9.l T3_10.l T4_7.r T5_0.r suffix3294 = some suffix3533 := by decide +kernel

private theorem ok_root_10_7_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_9.l T3_10.r T4_7.l T5_0.l suffix3533 = some suffix3554 := by decide +kernel

private theorem ok_root_10_7_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_3.l T2_9.l T3_10.r T4_7.l T5_0.r suffix3554 = some suffix3712 := by decide +kernel

private theorem ok_root_10_7_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_9.l T3_10.r T4_7.r T5_0.l suffix3712 = some suffix3721 := by decide +kernel

private theorem ok_root_10_7_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_3.l T2_9.l T3_10.r T4_7.r T5_0.r suffix3721 = some suffix3854 := by decide +kernel

private theorem ok_root_10_7_0_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.l suffix3855 = some suffix3856 := by decide +kernel

private theorem ok_root_10_7_0_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.r suffix3856 = some suffix3857 := by decide +kernel

private theorem ok_root_10_7_0_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.l suffix3857 = some suffix3876 := by decide +kernel

private theorem ok_root_10_7_0_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.r suffix3876 = some suffix3909 := by decide +kernel

private theorem ok_root_10_7_0_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.l suffix3909 = some suffix3916 := by decide +kernel

private theorem ok_root_10_7_0_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.r suffix3916 = some suffix3947 := by decide +kernel

private theorem ok_root_10_7_0_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.l suffix3947 = some suffix3964 := by decide +kernel

private theorem ok_root_10_7_0_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.r suffix3964 = some suffix3997 := by decide +kernel

private theorem ok_root_10_7_0_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.l suffix3997 = some suffix3998 := by decide +kernel

private theorem ok_root_10_7_0_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.r suffix3998 = some suffix3999 := by decide +kernel

private theorem ok_root_10_7_0_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.l suffix3999 = some suffix4000 := by decide +kernel

private theorem ok_root_10_7_0_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.r suffix4000 = some suffix4032 := by decide +kernel

private theorem ok_root_10_7_0_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.l suffix4032 = some suffix4033 := by decide +kernel

private theorem ok_root_10_7_0_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.r suffix4033 = some suffix4060 := by decide +kernel

private theorem ok_root_10_7_0_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.l suffix4060 = some suffix4081 := by decide +kernel

private theorem ok_root_10_7_0_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.r suffix4081 = some suffix4114 := by decide +kernel

private theorem ok_root_10_7_0_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.l suffix4114 = some suffix4114 := by decide +kernel

private theorem ok_root_10_7_0_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.r suffix4114 = some suffix4115 := by decide +kernel

private theorem ok_root_10_7_0_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.l suffix4115 = some suffix4116 := by decide +kernel

private theorem ok_root_10_7_0_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.r suffix4116 = some suffix4117 := by decide +kernel

private theorem ok_root_10_7_0_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.l suffix4117 = some suffix4117 := by decide +kernel

private theorem ok_root_10_7_0_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.r suffix4117 = some suffix4118 := by decide +kernel

private theorem ok_root_10_7_0_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.l suffix4118 = some suffix4119 := by decide +kernel

private theorem ok_root_10_7_0_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.r suffix4119 = some suffix4138 := by decide +kernel

private theorem ok_root_10_7_0_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.l suffix4138 = some suffix4138 := by decide +kernel

private theorem ok_root_10_7_0_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.r suffix4138 = some suffix4139 := by decide +kernel

private theorem ok_root_10_7_0_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.l suffix4139 = some suffix4140 := by decide +kernel

private theorem ok_root_10_7_0_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.r suffix4140 = some suffix4141 := by decide +kernel

private theorem ok_root_10_7_0_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.l suffix4141 = some suffix4141 := by decide +kernel

private theorem ok_root_10_7_0_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.r suffix4141 = some suffix4142 := by decide +kernel

private theorem ok_root_10_7_0_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.l suffix4142 = some suffix4143 := by decide +kernel

private theorem ok_root_10_7_0_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.r suffix4143 = some suffix4163 := by decide +kernel

private theorem ok_root_10_7_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_9.r T3_10.l T4_7.l T5_0.l suffix3854 = some suffix4163 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_10.l T4_7.l T5_0.l suffix3855 = some suffix4163
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4114)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3997)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3909)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
            · exact ok_root_10_7_0_b8_b0
            · exact ok_root_10_7_0_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3876)
            · exact ok_root_10_7_0_b8_b2
            · exact ok_root_10_7_0_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3916)
            · exact ok_root_10_7_0_b8_b4
            · exact ok_root_10_7_0_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3964)
            · exact ok_root_10_7_0_b8_b6
            · exact ok_root_10_7_0_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3998)
            · exact ok_root_10_7_0_b8_b8
            · exact ok_root_10_7_0_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4000)
            · exact ok_root_10_7_0_b8_b10
            · exact ok_root_10_7_0_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
            · exact ok_root_10_7_0_b8_b12
            · exact ok_root_10_7_0_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4081)
            · exact ok_root_10_7_0_b8_b14
            · exact ok_root_10_7_0_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4114)
            · exact ok_root_10_7_0_b8_b16
            · exact ok_root_10_7_0_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4116)
            · exact ok_root_10_7_0_b8_b18
            · exact ok_root_10_7_0_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
            · exact ok_root_10_7_0_b8_b20
            · exact ok_root_10_7_0_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4119)
            · exact ok_root_10_7_0_b8_b22
            · exact ok_root_10_7_0_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
            · exact ok_root_10_7_0_b8_b24
            · exact ok_root_10_7_0_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
            · exact ok_root_10_7_0_b8_b26
            · exact ok_root_10_7_0_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
            · exact ok_root_10_7_0_b8_b28
            · exact ok_root_10_7_0_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4143)
            · exact ok_root_10_7_0_b8_b30
            · exact ok_root_10_7_0_b8_b31

private theorem ok_root_10_7_0_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.l suffix4164 = some suffix4165 := by decide +kernel

private theorem ok_root_10_7_0_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.r suffix4165 = some suffix4166 := by decide +kernel

private theorem ok_root_10_7_0_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.l suffix4166 = some suffix4199 := by decide +kernel

private theorem ok_root_10_7_0_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.r suffix4199 = some suffix4232 := by decide +kernel

private theorem ok_root_10_7_0_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.l suffix4232 = some suffix4265 := by decide +kernel

private theorem ok_root_10_7_0_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.r suffix4265 = some suffix4298 := by decide +kernel

private theorem ok_root_10_7_0_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.l suffix4298 = some suffix4331 := by decide +kernel

private theorem ok_root_10_7_0_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.r suffix4331 = some suffix4364 := by decide +kernel

private theorem ok_root_10_7_0_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.l suffix4364 = some suffix4365 := by decide +kernel

private theorem ok_root_10_7_0_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.r suffix4365 = some suffix4366 := by decide +kernel

private theorem ok_root_10_7_0_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.l suffix4366 = some suffix4399 := by decide +kernel

private theorem ok_root_10_7_0_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.r suffix4399 = some suffix4432 := by decide +kernel

private theorem ok_root_10_7_0_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.l suffix4432 = some suffix4465 := by decide +kernel

private theorem ok_root_10_7_0_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.r suffix4465 = some suffix4497 := by decide +kernel

private theorem ok_root_10_7_0_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.l suffix4497 = some suffix4530 := by decide +kernel

private theorem ok_root_10_7_0_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.r suffix4530 = some suffix4563 := by decide +kernel

private theorem ok_root_10_7_0_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.l suffix4563 = some suffix4564 := by decide +kernel

private theorem ok_root_10_7_0_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.r suffix4564 = some suffix4565 := by decide +kernel

private theorem ok_root_10_7_0_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.l suffix4565 = some suffix4595 := by decide +kernel

private theorem ok_root_10_7_0_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.r suffix4595 = some suffix4596 := by decide +kernel

private theorem ok_root_10_7_0_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.l suffix4596 = some suffix4597 := by decide +kernel

private theorem ok_root_10_7_0_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.r suffix4597 = some suffix4598 := by decide +kernel

private theorem ok_root_10_7_0_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.l suffix4598 = some suffix4631 := by decide +kernel

private theorem ok_root_10_7_0_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.r suffix4631 = some suffix4664 := by decide +kernel

private theorem ok_root_10_7_0_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.l suffix4664 = some suffix4665 := by decide +kernel

private theorem ok_root_10_7_0_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.r suffix4665 = some suffix4666 := by decide +kernel

private theorem ok_root_10_7_0_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.l suffix4666 = some suffix4694 := by decide +kernel

private theorem ok_root_10_7_0_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.r suffix4694 = some suffix4695 := by decide +kernel

private theorem ok_root_10_7_0_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.l suffix4695 = some suffix4696 := by decide +kernel

private theorem ok_root_10_7_0_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.r suffix4696 = some suffix4697 := by decide +kernel

private theorem ok_root_10_7_0_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.l suffix4697 = some suffix4730 := by decide +kernel

private theorem ok_root_10_7_0_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.r suffix4730 = some suffix4763 := by decide +kernel

private theorem ok_root_10_7_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_3.l T2_9.r T3_10.l T4_7.l T5_0.r suffix4163 = some suffix4763 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_10.l T4_7.l T5_0.r suffix4164 = some suffix4763
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4563)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4364)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
            · exact ok_root_10_7_0_b9_b0
            · exact ok_root_10_7_0_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4199)
            · exact ok_root_10_7_0_b9_b2
            · exact ok_root_10_7_0_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
            · exact ok_root_10_7_0_b9_b4
            · exact ok_root_10_7_0_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4331)
            · exact ok_root_10_7_0_b9_b6
            · exact ok_root_10_7_0_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4365)
            · exact ok_root_10_7_0_b9_b8
            · exact ok_root_10_7_0_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
            · exact ok_root_10_7_0_b9_b10
            · exact ok_root_10_7_0_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4465)
            · exact ok_root_10_7_0_b9_b12
            · exact ok_root_10_7_0_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4530)
            · exact ok_root_10_7_0_b9_b14
            · exact ok_root_10_7_0_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4664)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4564)
            · exact ok_root_10_7_0_b9_b16
            · exact ok_root_10_7_0_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4595)
            · exact ok_root_10_7_0_b9_b18
            · exact ok_root_10_7_0_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4597)
            · exact ok_root_10_7_0_b9_b20
            · exact ok_root_10_7_0_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4631)
            · exact ok_root_10_7_0_b9_b22
            · exact ok_root_10_7_0_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4665)
            · exact ok_root_10_7_0_b9_b24
            · exact ok_root_10_7_0_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4694)
            · exact ok_root_10_7_0_b9_b26
            · exact ok_root_10_7_0_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4696)
            · exact ok_root_10_7_0_b9_b28
            · exact ok_root_10_7_0_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4730)
            · exact ok_root_10_7_0_b9_b30
            · exact ok_root_10_7_0_b9_b31

private theorem ok_root_10_7_0_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.l T5_0.l.l suffix4764 = some suffix4765 := by decide +kernel

private theorem ok_root_10_7_0_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.l T5_0.l.r suffix4765 = some suffix4797 := by decide +kernel

private theorem ok_root_10_7_0_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.r T5_0.l.l suffix4797 = some suffix4797 := by decide +kernel

private theorem ok_root_10_7_0_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.r T5_0.l.r suffix4797 = some suffix4798 := by decide +kernel

private theorem ok_root_10_7_0_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.l T5_0.l.l suffix4798 = some suffix4807 := by decide +kernel

private theorem ok_root_10_7_0_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.l T5_0.l.r suffix4807 = some suffix4840 := by decide +kernel

private theorem ok_root_10_7_0_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.r T5_0.l.l suffix4840 = some suffix4840 := by decide +kernel

private theorem ok_root_10_7_0_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.r T5_0.l.r suffix4840 = some suffix4853 := by decide +kernel

private theorem ok_root_10_7_0_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.l T5_0.l.l suffix4853 = some suffix4854 := by decide +kernel

private theorem ok_root_10_7_0_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.l T5_0.l.r suffix4854 = some suffix4887 := by decide +kernel

private theorem ok_root_10_7_0_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.r T5_0.l.l suffix4887 = some suffix4888 := by decide +kernel

private theorem ok_root_10_7_0_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.r T5_0.l.r suffix4888 = some suffix4889 := by decide +kernel

private theorem ok_root_10_7_0_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.l T5_0.l.l suffix4889 = some suffix4890 := by decide +kernel

private theorem ok_root_10_7_0_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.l T5_0.l.r suffix4890 = some suffix4923 := by decide +kernel

private theorem ok_root_10_7_0_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.r T5_0.l.l suffix4923 = some suffix4924 := by decide +kernel

private theorem ok_root_10_7_0_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.r T5_0.l.r suffix4924 = some suffix4949 := by decide +kernel

private theorem ok_root_10_7_0_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.l T5_0.l.l suffix4949 = some suffix4950 := by decide +kernel

private theorem ok_root_10_7_0_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.l T5_0.l.r suffix4950 = some suffix4965 := by decide +kernel

private theorem ok_root_10_7_0_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.r T5_0.l.l suffix4965 = some suffix4965 := by decide +kernel

private theorem ok_root_10_7_0_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.r T5_0.l.r suffix4965 = some suffix4967 := by decide +kernel

private theorem ok_root_10_7_0_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.l T5_0.l.l suffix4967 = some suffix4968 := by decide +kernel

private theorem ok_root_10_7_0_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.l T5_0.l.r suffix4968 = some suffix4989 := by decide +kernel

private theorem ok_root_10_7_0_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.r T5_0.l.l suffix4989 = some suffix4989 := by decide +kernel

private theorem ok_root_10_7_0_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.r T5_0.l.r suffix4989 = some suffix4990 := by decide +kernel

private theorem ok_root_10_7_0_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.l T5_0.l.l suffix4990 = some suffix4991 := by decide +kernel

private theorem ok_root_10_7_0_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.l T5_0.l.r suffix4991 = some suffix5012 := by decide +kernel

private theorem ok_root_10_7_0_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.r T5_0.l.l suffix5012 = some suffix5012 := by decide +kernel

private theorem ok_root_10_7_0_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.r T5_0.l.r suffix5012 = some suffix5019 := by decide +kernel

private theorem ok_root_10_7_0_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.l T5_0.l.l suffix5019 = some suffix5020 := by decide +kernel

private theorem ok_root_10_7_0_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.l T5_0.l.r suffix5020 = some suffix5045 := by decide +kernel

private theorem ok_root_10_7_0_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.r T5_0.l.l suffix5045 = some suffix5046 := by decide +kernel

private theorem ok_root_10_7_0_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.r T5_0.l.r suffix5046 = some suffix5065 := by decide +kernel

private theorem ok_root_10_7_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_9.r T3_10.l T4_7.r T5_0.l suffix4763 = some suffix5065 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_10.l T4_7.r T5_0.l suffix4764 = some suffix5065
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4853)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4765)
            · exact ok_root_10_7_0_b10_b0
            · exact ok_root_10_7_0_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4797)
            · exact ok_root_10_7_0_b10_b2
            · exact ok_root_10_7_0_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4807)
            · exact ok_root_10_7_0_b10_b4
            · exact ok_root_10_7_0_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4840)
            · exact ok_root_10_7_0_b10_b6
            · exact ok_root_10_7_0_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4854)
            · exact ok_root_10_7_0_b10_b8
            · exact ok_root_10_7_0_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4888)
            · exact ok_root_10_7_0_b10_b10
            · exact ok_root_10_7_0_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4890)
            · exact ok_root_10_7_0_b10_b12
            · exact ok_root_10_7_0_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4924)
            · exact ok_root_10_7_0_b10_b14
            · exact ok_root_10_7_0_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4990)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4950)
            · exact ok_root_10_7_0_b10_b16
            · exact ok_root_10_7_0_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4965)
            · exact ok_root_10_7_0_b10_b18
            · exact ok_root_10_7_0_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4968)
            · exact ok_root_10_7_0_b10_b20
            · exact ok_root_10_7_0_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4989)
            · exact ok_root_10_7_0_b10_b22
            · exact ok_root_10_7_0_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4991)
            · exact ok_root_10_7_0_b10_b24
            · exact ok_root_10_7_0_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5012)
            · exact ok_root_10_7_0_b10_b26
            · exact ok_root_10_7_0_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5020)
            · exact ok_root_10_7_0_b10_b28
            · exact ok_root_10_7_0_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5046)
            · exact ok_root_10_7_0_b10_b30
            · exact ok_root_10_7_0_b10_b31

private theorem ok_root_10_7_0_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.l T5_0.r.l suffix5066 = some suffix5099 := by decide +kernel

private theorem ok_root_10_7_0_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.l T5_0.r.r suffix5099 = some suffix5132 := by decide +kernel

private theorem ok_root_10_7_0_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.r T5_0.r.l suffix5132 = some suffix5149 := by decide +kernel

private theorem ok_root_10_7_0_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.r T5_0.r.r suffix5149 = some suffix5170 := by decide +kernel

private theorem ok_root_10_7_0_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.l T5_0.r.l suffix5170 = some suffix5203 := by decide +kernel

private theorem ok_root_10_7_0_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.l T5_0.r.r suffix5203 = some suffix5236 := by decide +kernel

private theorem ok_root_10_7_0_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.r T5_0.r.l suffix5236 = some suffix5265 := by decide +kernel

private theorem ok_root_10_7_0_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.r T5_0.r.r suffix5265 = some suffix5298 := by decide +kernel

private theorem ok_root_10_7_0_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.l T5_0.r.l suffix5298 = some suffix5331 := by decide +kernel

private theorem ok_root_10_7_0_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.l T5_0.r.r suffix5331 = some suffix5364 := by decide +kernel

private theorem ok_root_10_7_0_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.r T5_0.r.l suffix5364 = some suffix5390 := by decide +kernel

private theorem ok_root_10_7_0_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.r T5_0.r.r suffix5390 = some suffix5391 := by decide +kernel

private theorem ok_root_10_7_0_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.l T5_0.r.l suffix5391 = some suffix5424 := by decide +kernel

private theorem ok_root_10_7_0_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.l T5_0.r.r suffix5424 = some suffix5457 := by decide +kernel

private theorem ok_root_10_7_0_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.r T5_0.r.l suffix5457 = some suffix5490 := by decide +kernel

private theorem ok_root_10_7_0_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.r T5_0.r.r suffix5490 = some suffix5523 := by decide +kernel

private theorem ok_root_10_7_0_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.l T5_0.r.l suffix5523 = some suffix5553 := by decide +kernel

private theorem ok_root_10_7_0_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.l T5_0.r.r suffix5553 = some suffix5586 := by decide +kernel

private theorem ok_root_10_7_0_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.r T5_0.r.l suffix5586 = some suffix5594 := by decide +kernel

private theorem ok_root_10_7_0_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.r T5_0.r.r suffix5594 = some suffix5613 := by decide +kernel

private theorem ok_root_10_7_0_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.l T5_0.r.l suffix5613 = some suffix5646 := by decide +kernel

private theorem ok_root_10_7_0_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.l T5_0.r.r suffix5646 = some suffix5679 := by decide +kernel

private theorem ok_root_10_7_0_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.r T5_0.r.l suffix5679 = some suffix5705 := by decide +kernel

private theorem ok_root_10_7_0_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.r T5_0.r.r suffix5705 = some suffix5738 := by decide +kernel

private theorem ok_root_10_7_0_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.l T5_0.r.l suffix5738 = some suffix5771 := by decide +kernel

private theorem ok_root_10_7_0_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.l T5_0.r.r suffix5771 = some suffix5804 := by decide +kernel

private theorem ok_root_10_7_0_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.r T5_0.r.l suffix5804 = some suffix5831 := by decide +kernel

private theorem ok_root_10_7_0_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.r T5_0.r.r suffix5831 = some suffix5859 := by decide +kernel

private theorem ok_root_10_7_0_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.l T5_0.r.l suffix5859 = some suffix5892 := by decide +kernel

private theorem ok_root_10_7_0_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.l T5_0.r.r suffix5892 = some suffix5925 := by decide +kernel

private theorem ok_root_10_7_0_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.r T5_0.r.l suffix5925 = some suffix5958 := by decide +kernel

private theorem ok_root_10_7_0_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.r T5_0.r.r suffix5958 = some suffix5991 := by decide +kernel

private theorem ok_root_10_7_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_3.l T2_9.r T3_10.l T4_7.r T5_0.r suffix5065 = some suffix5991 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_10.l T4_7.r T5_0.r suffix5066 = some suffix5991
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5523)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5298)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5170)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5099)
            · exact ok_root_10_7_0_b11_b0
            · exact ok_root_10_7_0_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5149)
            · exact ok_root_10_7_0_b11_b2
            · exact ok_root_10_7_0_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5203)
            · exact ok_root_10_7_0_b11_b4
            · exact ok_root_10_7_0_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
            · exact ok_root_10_7_0_b11_b6
            · exact ok_root_10_7_0_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5331)
            · exact ok_root_10_7_0_b11_b8
            · exact ok_root_10_7_0_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5390)
            · exact ok_root_10_7_0_b11_b10
            · exact ok_root_10_7_0_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5424)
            · exact ok_root_10_7_0_b11_b12
            · exact ok_root_10_7_0_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5490)
            · exact ok_root_10_7_0_b11_b14
            · exact ok_root_10_7_0_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5738)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5553)
            · exact ok_root_10_7_0_b11_b16
            · exact ok_root_10_7_0_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5594)
            · exact ok_root_10_7_0_b11_b18
            · exact ok_root_10_7_0_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
            · exact ok_root_10_7_0_b11_b20
            · exact ok_root_10_7_0_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5705)
            · exact ok_root_10_7_0_b11_b22
            · exact ok_root_10_7_0_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5771)
            · exact ok_root_10_7_0_b11_b24
            · exact ok_root_10_7_0_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5831)
            · exact ok_root_10_7_0_b11_b26
            · exact ok_root_10_7_0_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5892)
            · exact ok_root_10_7_0_b11_b28
            · exact ok_root_10_7_0_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5958)
            · exact ok_root_10_7_0_b11_b30
            · exact ok_root_10_7_0_b11_b31

private theorem ok_root_10_7_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_9.r T3_10.r T4_7.l T5_0.l suffix5991 = some suffix6121 := by decide +kernel

private theorem ok_root_10_7_0_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.r.l T4_7.l.l T5_0.r.l suffix6122 = some suffix6153 := by decide +kernel

private theorem ok_root_10_7_0_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.r.l T4_7.l.l T5_0.r.r suffix6153 = some suffix6186 := by decide +kernel

private theorem ok_root_10_7_0_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.r.l T4_7.l.r T5_0.r.l suffix6186 = some suffix6219 := by decide +kernel

private theorem ok_root_10_7_0_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.r.l T4_7.l.r T5_0.r.r suffix6219 = some suffix6252 := by decide +kernel

private theorem ok_root_10_7_0_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.r.r T4_7.l.l T5_0.r.l suffix6252 = some suffix6253 := by decide +kernel

private theorem ok_root_10_7_0_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.r.r T4_7.l.l T5_0.r.r suffix6253 = some suffix6254 := by decide +kernel

private theorem ok_root_10_7_0_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.r.r T4_7.l.r T5_0.r.l suffix6254 = some suffix6255 := by decide +kernel

private theorem ok_root_10_7_0_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.r.r T4_7.l.r T5_0.r.r suffix6255 = some suffix6256 := by decide +kernel

private theorem ok_root_10_7_0_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.r.l T4_7.l.l T5_0.r.l suffix6256 = some suffix6286 := by decide +kernel

private theorem ok_root_10_7_0_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.r.l T4_7.l.l T5_0.r.r suffix6286 = some suffix6317 := by decide +kernel

private theorem ok_root_10_7_0_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.r.l T4_7.l.r T5_0.r.l suffix6317 = some suffix6350 := by decide +kernel

private theorem ok_root_10_7_0_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.r.l T4_7.l.r T5_0.r.r suffix6350 = some suffix6383 := by decide +kernel

private theorem ok_root_10_7_0_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.r.r T4_7.l.l T5_0.r.l suffix6383 = some suffix6384 := by decide +kernel

private theorem ok_root_10_7_0_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.r.r T4_7.l.l T5_0.r.r suffix6384 = some suffix6385 := by decide +kernel

private theorem ok_root_10_7_0_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.r.r T4_7.l.r T5_0.r.l suffix6385 = some suffix6386 := by decide +kernel

private theorem ok_root_10_7_0_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.r.r T4_7.l.r T5_0.r.r suffix6386 = some suffix6387 := by decide +kernel

private theorem ok_root_10_7_0_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.r.l T4_7.l.l T5_0.r.l suffix6387 = some suffix6388 := by decide +kernel

private theorem ok_root_10_7_0_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.r.l T4_7.l.l T5_0.r.r suffix6388 = some suffix6389 := by decide +kernel

private theorem ok_root_10_7_0_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.r.l T4_7.l.r T5_0.r.l suffix6389 = some suffix6417 := by decide +kernel

private theorem ok_root_10_7_0_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.r.l T4_7.l.r T5_0.r.r suffix6417 = some suffix6450 := by decide +kernel

private theorem ok_root_10_7_0_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.r.r T4_7.l.l T5_0.r.l suffix6450 = some suffix6450 := by decide +kernel

private theorem ok_root_10_7_0_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.r.r T4_7.l.l T5_0.r.r suffix6450 = some suffix6451 := by decide +kernel

private theorem ok_root_10_7_0_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.r.r T4_7.l.r T5_0.r.l suffix6451 = some suffix6452 := by decide +kernel

private theorem ok_root_10_7_0_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.r.r T4_7.l.r T5_0.r.r suffix6452 = some suffix6453 := by decide +kernel

private theorem ok_root_10_7_0_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.r.l T4_7.l.l T5_0.r.l suffix6453 = some suffix6454 := by decide +kernel

private theorem ok_root_10_7_0_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.r.l T4_7.l.l T5_0.r.r suffix6454 = some suffix6455 := by decide +kernel

private theorem ok_root_10_7_0_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.r.l T4_7.l.r T5_0.r.l suffix6455 = some suffix6486 := by decide +kernel

private theorem ok_root_10_7_0_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.r.l T4_7.l.r T5_0.r.r suffix6486 = some suffix6519 := by decide +kernel

private theorem ok_root_10_7_0_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.r.r T4_7.l.l T5_0.r.l suffix6519 = some suffix6519 := by decide +kernel

private theorem ok_root_10_7_0_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.r.r T4_7.l.l T5_0.r.r suffix6519 = some suffix6520 := by decide +kernel

private theorem ok_root_10_7_0_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.r.r T4_7.l.r T5_0.r.l suffix6520 = some suffix6521 := by decide +kernel

private theorem ok_root_10_7_0_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.r.r T4_7.l.r T5_0.r.r suffix6521 = some suffix6522 := by decide +kernel

private theorem ok_root_10_7_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_3.l T2_9.r T3_10.r T4_7.l T5_0.r suffix6121 = some suffix6522 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_10.r T4_7.l T5_0.r suffix6122 = some suffix6522
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6387)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6256)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6252)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6153)
            · exact ok_root_10_7_0_b13_b0
            · exact ok_root_10_7_0_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6219)
            · exact ok_root_10_7_0_b13_b2
            · exact ok_root_10_7_0_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6253)
            · exact ok_root_10_7_0_b13_b4
            · exact ok_root_10_7_0_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6255)
            · exact ok_root_10_7_0_b13_b6
            · exact ok_root_10_7_0_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6383)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6286)
            · exact ok_root_10_7_0_b13_b8
            · exact ok_root_10_7_0_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6350)
            · exact ok_root_10_7_0_b13_b10
            · exact ok_root_10_7_0_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6384)
            · exact ok_root_10_7_0_b13_b12
            · exact ok_root_10_7_0_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6386)
            · exact ok_root_10_7_0_b13_b14
            · exact ok_root_10_7_0_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6453)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6450)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6388)
            · exact ok_root_10_7_0_b13_b16
            · exact ok_root_10_7_0_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
            · exact ok_root_10_7_0_b13_b18
            · exact ok_root_10_7_0_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6450)
            · exact ok_root_10_7_0_b13_b20
            · exact ok_root_10_7_0_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6452)
            · exact ok_root_10_7_0_b13_b22
            · exact ok_root_10_7_0_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6519)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6454)
            · exact ok_root_10_7_0_b13_b24
            · exact ok_root_10_7_0_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6486)
            · exact ok_root_10_7_0_b13_b26
            · exact ok_root_10_7_0_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6519)
            · exact ok_root_10_7_0_b13_b28
            · exact ok_root_10_7_0_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6521)
            · exact ok_root_10_7_0_b13_b30
            · exact ok_root_10_7_0_b13_b31

private theorem ok_root_10_7_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_9.r T3_10.r T4_7.r T5_0.l suffix6522 = some suffix6651 := by decide +kernel

private theorem ok_root_10_7_0_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.r.l T4_7.r.l T5_0.r.l suffix6652 = some suffix6685 := by decide +kernel

private theorem ok_root_10_7_0_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.r.l T4_7.r.l T5_0.r.r suffix6685 = some suffix6718 := by decide +kernel

private theorem ok_root_10_7_0_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.r.l T4_7.r.r T5_0.r.l suffix6718 = some suffix6744 := by decide +kernel

private theorem ok_root_10_7_0_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.r.l T4_7.r.r T5_0.r.r suffix6744 = some suffix6777 := by decide +kernel

private theorem ok_root_10_7_0_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.r.r T4_7.r.l T5_0.r.l suffix6777 = some suffix6778 := by decide +kernel

private theorem ok_root_10_7_0_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.r.r T4_7.r.l T5_0.r.r suffix6778 = some suffix6779 := by decide +kernel

private theorem ok_root_10_7_0_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.r.r T4_7.r.r T5_0.r.l suffix6779 = some suffix6780 := by decide +kernel

private theorem ok_root_10_7_0_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.r.r T4_7.r.r T5_0.r.r suffix6780 = some suffix6781 := by decide +kernel

private theorem ok_root_10_7_0_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.r.l T4_7.r.l T5_0.r.l suffix6781 = some suffix6814 := by decide +kernel

private theorem ok_root_10_7_0_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.r.l T4_7.r.l T5_0.r.r suffix6814 = some suffix6847 := by decide +kernel

private theorem ok_root_10_7_0_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.r.l T4_7.r.r T5_0.r.l suffix6847 = some suffix6880 := by decide +kernel

private theorem ok_root_10_7_0_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.r.l T4_7.r.r T5_0.r.r suffix6880 = some suffix6913 := by decide +kernel

private theorem ok_root_10_7_0_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.r.r T4_7.r.l T5_0.r.l suffix6913 = some suffix6914 := by decide +kernel

private theorem ok_root_10_7_0_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.r.r T4_7.r.l T5_0.r.r suffix6914 = some suffix6915 := by decide +kernel

private theorem ok_root_10_7_0_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.r.r T4_7.r.r T5_0.r.l suffix6915 = some suffix6916 := by decide +kernel

private theorem ok_root_10_7_0_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.r.r T4_7.r.r T5_0.r.r suffix6916 = some suffix6917 := by decide +kernel

private theorem ok_root_10_7_0_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.r.l T4_7.r.l T5_0.r.l suffix6917 = some suffix6947 := by decide +kernel

private theorem ok_root_10_7_0_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.r.l T4_7.r.l T5_0.r.r suffix6947 = some suffix6980 := by decide +kernel

private theorem ok_root_10_7_0_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.r.l T4_7.r.r T5_0.r.l suffix6980 = some suffix6997 := by decide +kernel

private theorem ok_root_10_7_0_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.r.l T4_7.r.r T5_0.r.r suffix6997 = some suffix7029 := by decide +kernel

private theorem ok_root_10_7_0_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.r.r T4_7.r.l T5_0.r.l suffix7029 = some suffix7030 := by decide +kernel

private theorem ok_root_10_7_0_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.r.r T4_7.r.l T5_0.r.r suffix7030 = some suffix7031 := by decide +kernel

private theorem ok_root_10_7_0_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.r.r T4_7.r.r T5_0.r.l suffix7031 = some suffix7032 := by decide +kernel

private theorem ok_root_10_7_0_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.r.r T4_7.r.r T5_0.r.r suffix7032 = some suffix7033 := by decide +kernel

private theorem ok_root_10_7_0_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.r.l T4_7.r.l T5_0.r.l suffix7033 = some suffix7066 := by decide +kernel

private theorem ok_root_10_7_0_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.r.l T4_7.r.l T5_0.r.r suffix7066 = some suffix7099 := by decide +kernel

private theorem ok_root_10_7_0_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.r.l T4_7.r.r T5_0.r.l suffix7099 = some suffix7129 := by decide +kernel

private theorem ok_root_10_7_0_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.r.l T4_7.r.r T5_0.r.r suffix7129 = some suffix7162 := by decide +kernel

private theorem ok_root_10_7_0_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.r.r T4_7.r.l T5_0.r.l suffix7162 = some suffix7163 := by decide +kernel

private theorem ok_root_10_7_0_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.r.r T4_7.r.l T5_0.r.r suffix7163 = some suffix7164 := by decide +kernel

private theorem ok_root_10_7_0_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.r.r T4_7.r.r T5_0.r.l suffix7164 = some suffix7165 := by decide +kernel

private theorem ok_root_10_7_0_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.r.r T4_7.r.r T5_0.r.r suffix7165 = some suffix7166 := by decide +kernel

private theorem ok_root_10_7_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_3.l T2_9.r T3_10.r T4_7.r T5_0.r suffix6651 = some suffix7166 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_10.r T4_7.r T5_0.r suffix6652 = some suffix7166
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6917)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6781)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6777)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6685)
            · exact ok_root_10_7_0_b15_b0
            · exact ok_root_10_7_0_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6744)
            · exact ok_root_10_7_0_b15_b2
            · exact ok_root_10_7_0_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6778)
            · exact ok_root_10_7_0_b15_b4
            · exact ok_root_10_7_0_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6780)
            · exact ok_root_10_7_0_b15_b6
            · exact ok_root_10_7_0_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6913)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6847)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6814)
            · exact ok_root_10_7_0_b15_b8
            · exact ok_root_10_7_0_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6880)
            · exact ok_root_10_7_0_b15_b10
            · exact ok_root_10_7_0_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6914)
            · exact ok_root_10_7_0_b15_b12
            · exact ok_root_10_7_0_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6916)
            · exact ok_root_10_7_0_b15_b14
            · exact ok_root_10_7_0_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7033)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6947)
            · exact ok_root_10_7_0_b15_b16
            · exact ok_root_10_7_0_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6997)
            · exact ok_root_10_7_0_b15_b18
            · exact ok_root_10_7_0_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7030)
            · exact ok_root_10_7_0_b15_b20
            · exact ok_root_10_7_0_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7032)
            · exact ok_root_10_7_0_b15_b22
            · exact ok_root_10_7_0_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7162)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
            · exact ok_root_10_7_0_b15_b24
            · exact ok_root_10_7_0_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7129)
            · exact ok_root_10_7_0_b15_b26
            · exact ok_root_10_7_0_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7163)
            · exact ok_root_10_7_0_b15_b28
            · exact ok_root_10_7_0_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7165)
            · exact ok_root_10_7_0_b15_b30
            · exact ok_root_10_7_0_b15_b31

private theorem ok_root_10_7_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_3.r T2_9.l T3_10.l T4_7.l T5_0.l suffix7166 = some suffix7167 := by decide +kernel

private theorem ok_root_10_7_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_3.r T2_9.l T3_10.l T4_7.l T5_0.r suffix7167 = some suffix7172 := by decide +kernel

private theorem ok_root_10_7_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_3.r T2_9.l T3_10.l T4_7.r T5_0.l suffix7172 = some suffix7173 := by decide +kernel

private theorem ok_root_10_7_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_3.r T2_9.l T3_10.l T4_7.r T5_0.r suffix7173 = some suffix7179 := by decide +kernel

private theorem ok_root_10_7_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_3.r T2_9.l T3_10.r T4_7.l T5_0.l suffix7179 = some suffix7179 := by decide +kernel

private theorem ok_root_10_7_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_3.r T2_9.l T3_10.r T4_7.l T5_0.r suffix7179 = some suffix7180 := by decide +kernel

private theorem ok_root_10_7_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_3.r T2_9.l T3_10.r T4_7.r T5_0.l suffix7180 = some suffix7180 := by decide +kernel

private theorem ok_root_10_7_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_3.r T2_9.l T3_10.r T4_7.r T5_0.r suffix7180 = some suffix7183 := by decide +kernel

private theorem ok_root_10_7_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_3.r T2_9.r T3_10.l T4_7.l T5_0.l suffix7183 = some suffix7184 := by decide +kernel

private theorem ok_root_10_7_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_3.r T2_9.r T3_10.l T4_7.l T5_0.r suffix7184 = some suffix7193 := by decide +kernel

private theorem ok_root_10_7_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_3.r T2_9.r T3_10.l T4_7.r T5_0.l suffix7193 = some suffix7200 := by decide +kernel

private theorem ok_root_10_7_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_3.r T2_9.r T3_10.l T4_7.r T5_0.r suffix7200 = some suffix7433 := by decide +kernel

private theorem ok_root_10_7_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_3.r T2_9.r T3_10.r T4_7.l T5_0.l suffix7433 = some suffix7434 := by decide +kernel

private theorem ok_root_10_7_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_3.r T2_9.r T3_10.r T4_7.l T5_0.r suffix7434 = some suffix7441 := by decide +kernel

private theorem ok_root_10_7_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_3.r T2_9.r T3_10.r T4_7.r T5_0.l suffix7441 = some suffix7444 := by decide +kernel

private theorem ok_root_10_7_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_3.r T2_9.r T3_10.r T4_7.r T5_0.r suffix7444 = some suffix7581 := by decide +kernel

private theorem ok_root_10_7_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_10.v).add T4_7.v).add T5_0.v) T1_3 T2_9 T3_10 T4_7 T5_0 suffix2818 = some suffix7581 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_9 T3_10 T4_7 T5_0 suffix2819 = some suffix7581
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7166)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3854)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3533)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2935)
            · exact ok_root_10_7_0_b0
            · exact ok_root_10_7_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
            · exact ok_root_10_7_0_b2
            · exact ok_root_10_7_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
            · exact ok_root_10_7_0_b4
            · exact ok_root_10_7_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3721)
            · exact ok_root_10_7_0_b6
            · exact ok_root_10_7_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5991)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
            · exact ok_root_10_7_0_b8
            · exact ok_root_10_7_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5065)
            · exact ok_root_10_7_0_b10
            · exact ok_root_10_7_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6121)
            · exact ok_root_10_7_0_b12
            · exact ok_root_10_7_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6651)
            · exact ok_root_10_7_0_b14
            · exact ok_root_10_7_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7183)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7167)
            · exact ok_root_10_7_0_b16
            · exact ok_root_10_7_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7173)
            · exact ok_root_10_7_0_b18
            · exact ok_root_10_7_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7179)
            · exact ok_root_10_7_0_b20
            · exact ok_root_10_7_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7180)
            · exact ok_root_10_7_0_b22
            · exact ok_root_10_7_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7433)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7184)
            · exact ok_root_10_7_0_b24
            · exact ok_root_10_7_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
            · exact ok_root_10_7_0_b26
            · exact ok_root_10_7_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7434)
            · exact ok_root_10_7_0_b28
            · exact ok_root_10_7_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7444)
            · exact ok_root_10_7_0_b30
            · exact ok_root_10_7_0_b31

private theorem ok_root_10_7_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_3.l T2_9.l T3_10.l T4_7.l T5_1.l suffix7582 = some suffix7628 := by decide +kernel

private theorem ok_root_10_7_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_3.l T2_9.l T3_10.l T4_7.l T5_1.r suffix7628 = some suffix7629 := by decide +kernel

private theorem ok_root_10_7_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_3.l T2_9.l T3_10.l T4_7.r T5_1.l suffix7629 = some suffix7715 := by decide +kernel

private theorem ok_root_10_7_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_3.l T2_9.l T3_10.l T4_7.r T5_1.r suffix7715 = some suffix7716 := by decide +kernel

private theorem ok_root_10_7_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_3.l T2_9.l T3_10.r T4_7.l T5_1.l suffix7716 = some suffix7765 := by decide +kernel

private theorem ok_root_10_7_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_3.l T2_9.l T3_10.r T4_7.l T5_1.r suffix7765 = some suffix7766 := by decide +kernel

private theorem ok_root_10_7_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.l T2_9.l T3_10.r T4_7.r T5_1.l suffix7766 = some suffix7847 := by decide +kernel

private theorem ok_root_10_7_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.l T2_9.l T3_10.r T4_7.r T5_1.r suffix7847 = some suffix7848 := by decide +kernel

private theorem ok_root_10_7_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_3.l T2_9.r T3_10.l T4_7.l T5_1.l suffix7848 = some suffix8088 := by decide +kernel

private theorem ok_root_10_7_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_3.l T2_9.r T3_10.l T4_7.l T5_1.r suffix8088 = some suffix8089 := by decide +kernel

private theorem ok_root_10_7_1_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.l T5_1.l.l suffix8090 = some suffix8115 := by decide +kernel

private theorem ok_root_10_7_1_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.l T5_1.l.r suffix8115 = some suffix8116 := by decide +kernel

private theorem ok_root_10_7_1_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.r T5_1.l.l suffix8116 = some suffix8117 := by decide +kernel

private theorem ok_root_10_7_1_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.r T5_1.l.r suffix8117 = some suffix8118 := by decide +kernel

private theorem ok_root_10_7_1_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.l T5_1.l.l suffix8118 = some suffix8151 := by decide +kernel

private theorem ok_root_10_7_1_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.l T5_1.l.r suffix8151 = some suffix8152 := by decide +kernel

private theorem ok_root_10_7_1_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.r T5_1.l.l suffix8152 = some suffix8183 := by decide +kernel

private theorem ok_root_10_7_1_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.r T5_1.l.r suffix8183 = some suffix8184 := by decide +kernel

private theorem ok_root_10_7_1_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.l T5_1.l.l suffix8184 = some suffix8206 := by decide +kernel

private theorem ok_root_10_7_1_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.l T5_1.l.r suffix8206 = some suffix8207 := by decide +kernel

private theorem ok_root_10_7_1_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.r T5_1.l.l suffix8207 = some suffix8208 := by decide +kernel

private theorem ok_root_10_7_1_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.r T5_1.l.r suffix8208 = some suffix8208 := by decide +kernel

private theorem ok_root_10_7_1_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.l T5_1.l.l suffix8208 = some suffix8241 := by decide +kernel

private theorem ok_root_10_7_1_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.l T5_1.l.r suffix8241 = some suffix8259 := by decide +kernel

private theorem ok_root_10_7_1_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.r T5_1.l.l suffix8259 = some suffix8284 := by decide +kernel

private theorem ok_root_10_7_1_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.r T5_1.l.r suffix8284 = some suffix8285 := by decide +kernel

private theorem ok_root_10_7_1_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.l T5_1.l.l suffix8285 = some suffix8308 := by decide +kernel

private theorem ok_root_10_7_1_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.l T5_1.l.r suffix8308 = some suffix8309 := by decide +kernel

private theorem ok_root_10_7_1_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.r T5_1.l.l suffix8309 = some suffix8320 := by decide +kernel

private theorem ok_root_10_7_1_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.r T5_1.l.r suffix8320 = some suffix8321 := by decide +kernel

private theorem ok_root_10_7_1_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.l T5_1.l.l suffix8321 = some suffix8354 := by decide +kernel

private theorem ok_root_10_7_1_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.l T5_1.l.r suffix8354 = some suffix8355 := by decide +kernel

private theorem ok_root_10_7_1_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.r T5_1.l.l suffix8355 = some suffix8388 := by decide +kernel

private theorem ok_root_10_7_1_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.r T5_1.l.r suffix8388 = some suffix8389 := by decide +kernel

private theorem ok_root_10_7_1_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.l T5_1.l.l suffix8389 = some suffix8413 := by decide +kernel

private theorem ok_root_10_7_1_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.l T5_1.l.r suffix8413 = some suffix8414 := by decide +kernel

private theorem ok_root_10_7_1_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.r T5_1.l.l suffix8414 = some suffix8433 := by decide +kernel

private theorem ok_root_10_7_1_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.r T5_1.l.r suffix8433 = some suffix8434 := by decide +kernel

private theorem ok_root_10_7_1_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.l T5_1.l.l suffix8434 = some suffix8467 := by decide +kernel

private theorem ok_root_10_7_1_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.l T5_1.l.r suffix8467 = some suffix8490 := by decide +kernel

private theorem ok_root_10_7_1_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.r T5_1.l.l suffix8490 = some suffix8523 := by decide +kernel

private theorem ok_root_10_7_1_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.r T5_1.l.r suffix8523 = some suffix8524 := by decide +kernel

private theorem ok_root_10_7_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_3.l T2_9.r T3_10.l T4_7.r T5_1.l suffix8089 = some suffix8524 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_10.l T4_7.r T5_1.l suffix8090 = some suffix8524
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8285)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8184)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8115)
            · exact ok_root_10_7_1_b10_b0
            · exact ok_root_10_7_1_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8117)
            · exact ok_root_10_7_1_b10_b2
            · exact ok_root_10_7_1_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8151)
            · exact ok_root_10_7_1_b10_b4
            · exact ok_root_10_7_1_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8183)
            · exact ok_root_10_7_1_b10_b6
            · exact ok_root_10_7_1_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8206)
            · exact ok_root_10_7_1_b10_b8
            · exact ok_root_10_7_1_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
            · exact ok_root_10_7_1_b10_b10
            · exact ok_root_10_7_1_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8241)
            · exact ok_root_10_7_1_b10_b12
            · exact ok_root_10_7_1_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8284)
            · exact ok_root_10_7_1_b10_b14
            · exact ok_root_10_7_1_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8389)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8308)
            · exact ok_root_10_7_1_b10_b16
            · exact ok_root_10_7_1_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8320)
            · exact ok_root_10_7_1_b10_b18
            · exact ok_root_10_7_1_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8354)
            · exact ok_root_10_7_1_b10_b20
            · exact ok_root_10_7_1_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8388)
            · exact ok_root_10_7_1_b10_b22
            · exact ok_root_10_7_1_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8413)
            · exact ok_root_10_7_1_b10_b24
            · exact ok_root_10_7_1_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8433)
            · exact ok_root_10_7_1_b10_b26
            · exact ok_root_10_7_1_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8467)
            · exact ok_root_10_7_1_b10_b28
            · exact ok_root_10_7_1_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8523)
            · exact ok_root_10_7_1_b10_b30
            · exact ok_root_10_7_1_b10_b31

private theorem ok_root_10_7_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_3.l T2_9.r T3_10.l T4_7.r T5_1.r suffix8524 = some suffix8525 := by decide +kernel

private theorem ok_root_10_7_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_3.l T2_9.r T3_10.r T4_7.l T5_1.l suffix8525 = some suffix8700 := by decide +kernel

private theorem ok_root_10_7_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_3.l T2_9.r T3_10.r T4_7.l T5_1.r suffix8700 = some suffix8701 := by decide +kernel

private theorem ok_root_10_7_1_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.l T3_10.r.l T4_7.r.l T5_1.l.l suffix8702 = some suffix8735 := by decide +kernel

private theorem ok_root_10_7_1_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.l T3_10.r.l T4_7.r.l T5_1.l.r suffix8735 = some suffix8768 := by decide +kernel

private theorem ok_root_10_7_1_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.l T3_10.r.l T4_7.r.r T5_1.l.l suffix8768 = some suffix8801 := by decide +kernel

private theorem ok_root_10_7_1_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.l T3_10.r.l T4_7.r.r T5_1.l.r suffix8801 = some suffix8802 := by decide +kernel

private theorem ok_root_10_7_1_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.l T3_10.r.r T4_7.r.l T5_1.l.l suffix8802 = some suffix8803 := by decide +kernel

private theorem ok_root_10_7_1_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.l T3_10.r.r T4_7.r.l T5_1.l.r suffix8803 = some suffix8804 := by decide +kernel

private theorem ok_root_10_7_1_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.l T3_10.r.r T4_7.r.r T5_1.l.l suffix8804 = some suffix8805 := by decide +kernel

private theorem ok_root_10_7_1_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.l T3_10.r.r T4_7.r.r T5_1.l.r suffix8805 = some suffix8806 := by decide +kernel

private theorem ok_root_10_7_1_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.r T3_10.r.l T4_7.r.l T5_1.l.l suffix8806 = some suffix8839 := by decide +kernel

private theorem ok_root_10_7_1_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.r T3_10.r.l T4_7.r.l T5_1.l.r suffix8839 = some suffix8871 := by decide +kernel

private theorem ok_root_10_7_1_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.r T3_10.r.l T4_7.r.r T5_1.l.l suffix8871 = some suffix8904 := by decide +kernel

private theorem ok_root_10_7_1_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.r T3_10.r.l T4_7.r.r T5_1.l.r suffix8904 = some suffix8905 := by decide +kernel

private theorem ok_root_10_7_1_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.r T3_10.r.r T4_7.r.l T5_1.l.l suffix8905 = some suffix8906 := by decide +kernel

private theorem ok_root_10_7_1_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.r T3_10.r.r T4_7.r.l T5_1.l.r suffix8906 = some suffix8907 := by decide +kernel

private theorem ok_root_10_7_1_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_9.r.r T3_10.r.r T4_7.r.r T5_1.l.l suffix8907 = some suffix8908 := by decide +kernel

private theorem ok_root_10_7_1_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_9.r.r T3_10.r.r T4_7.r.r T5_1.l.r suffix8908 = some suffix8909 := by decide +kernel

private theorem ok_root_10_7_1_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.l T3_10.r.l T4_7.r.l T5_1.l.l suffix8909 = some suffix8942 := by decide +kernel

private theorem ok_root_10_7_1_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.l T3_10.r.l T4_7.r.l T5_1.l.r suffix8942 = some suffix8943 := by decide +kernel

private theorem ok_root_10_7_1_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.l T3_10.r.l T4_7.r.r T5_1.l.l suffix8943 = some suffix8976 := by decide +kernel

private theorem ok_root_10_7_1_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.l T3_10.r.l T4_7.r.r T5_1.l.r suffix8976 = some suffix9009 := by decide +kernel

private theorem ok_root_10_7_1_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.l T3_10.r.r T4_7.r.l T5_1.l.l suffix9009 = some suffix9010 := by decide +kernel

private theorem ok_root_10_7_1_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.l T3_10.r.r T4_7.r.l T5_1.l.r suffix9010 = some suffix9011 := by decide +kernel

private theorem ok_root_10_7_1_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.l T3_10.r.r T4_7.r.r T5_1.l.l suffix9011 = some suffix9012 := by decide +kernel

private theorem ok_root_10_7_1_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.l T3_10.r.r T4_7.r.r T5_1.l.r suffix9012 = some suffix9013 := by decide +kernel

private theorem ok_root_10_7_1_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.r T3_10.r.l T4_7.r.l T5_1.l.l suffix9013 = some suffix9046 := by decide +kernel

private theorem ok_root_10_7_1_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.r T3_10.r.l T4_7.r.l T5_1.l.r suffix9046 = some suffix9079 := by decide +kernel

private theorem ok_root_10_7_1_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.r T3_10.r.l T4_7.r.r T5_1.l.l suffix9079 = some suffix9112 := by decide +kernel

private theorem ok_root_10_7_1_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.r T3_10.r.l T4_7.r.r T5_1.l.r suffix9112 = some suffix9113 := by decide +kernel

private theorem ok_root_10_7_1_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.r T3_10.r.r T4_7.r.l T5_1.l.l suffix9113 = some suffix9114 := by decide +kernel

private theorem ok_root_10_7_1_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.r T3_10.r.r T4_7.r.l T5_1.l.r suffix9114 = some suffix9115 := by decide +kernel

private theorem ok_root_10_7_1_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_9.r.r T3_10.r.r T4_7.r.r T5_1.l.l suffix9115 = some suffix9116 := by decide +kernel

private theorem ok_root_10_7_1_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_9.r.r T3_10.r.r T4_7.r.r T5_1.l.r suffix9116 = some suffix9117 := by decide +kernel

private theorem ok_root_10_7_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.l T2_9.r T3_10.r T4_7.r T5_1.l suffix8701 = some suffix9117 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_10.r T4_7.r T5_1.l suffix8702 = some suffix9117
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8909)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8806)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8802)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8735)
            · exact ok_root_10_7_1_b14_b0
            · exact ok_root_10_7_1_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8801)
            · exact ok_root_10_7_1_b14_b2
            · exact ok_root_10_7_1_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8803)
            · exact ok_root_10_7_1_b14_b4
            · exact ok_root_10_7_1_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8805)
            · exact ok_root_10_7_1_b14_b6
            · exact ok_root_10_7_1_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8839)
            · exact ok_root_10_7_1_b14_b8
            · exact ok_root_10_7_1_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8904)
            · exact ok_root_10_7_1_b14_b10
            · exact ok_root_10_7_1_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8906)
            · exact ok_root_10_7_1_b14_b12
            · exact ok_root_10_7_1_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8908)
            · exact ok_root_10_7_1_b14_b14
            · exact ok_root_10_7_1_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9013)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9009)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8942)
            · exact ok_root_10_7_1_b14_b16
            · exact ok_root_10_7_1_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8976)
            · exact ok_root_10_7_1_b14_b18
            · exact ok_root_10_7_1_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9010)
            · exact ok_root_10_7_1_b14_b20
            · exact ok_root_10_7_1_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9012)
            · exact ok_root_10_7_1_b14_b22
            · exact ok_root_10_7_1_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9113)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9046)
            · exact ok_root_10_7_1_b14_b24
            · exact ok_root_10_7_1_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9112)
            · exact ok_root_10_7_1_b14_b26
            · exact ok_root_10_7_1_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9114)
            · exact ok_root_10_7_1_b14_b28
            · exact ok_root_10_7_1_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9116)
            · exact ok_root_10_7_1_b14_b30
            · exact ok_root_10_7_1_b14_b31

private theorem ok_root_10_7_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.l T2_9.r T3_10.r T4_7.r T5_1.r suffix9117 = some suffix9134 := by decide +kernel

private theorem ok_root_10_7_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_9.l T3_10.l T4_7.l T5_1.l suffix9134 = some suffix9135 := by decide +kernel

private theorem ok_root_10_7_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_9.l T3_10.l T4_7.l T5_1.r suffix9135 = some suffix9135 := by decide +kernel

private theorem ok_root_10_7_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_9.l T3_10.l T4_7.r T5_1.l suffix9135 = some suffix9141 := by decide +kernel

private theorem ok_root_10_7_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_9.l T3_10.l T4_7.r T5_1.r suffix9141 = some suffix9142 := by decide +kernel

private theorem ok_root_10_7_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_9.l T3_10.r T4_7.l T5_1.l suffix9142 = some suffix9143 := by decide +kernel

private theorem ok_root_10_7_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_9.l T3_10.r T4_7.l T5_1.r suffix9143 = some suffix9143 := by decide +kernel

private theorem ok_root_10_7_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_9.l T3_10.r T4_7.r T5_1.l suffix9143 = some suffix9152 := by decide +kernel

private theorem ok_root_10_7_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_9.l T3_10.r T4_7.r T5_1.r suffix9152 = some suffix9153 := by decide +kernel

private theorem ok_root_10_7_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_9.r T3_10.l T4_7.l T5_1.l suffix9153 = some suffix9160 := by decide +kernel

private theorem ok_root_10_7_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_9.r T3_10.l T4_7.l T5_1.r suffix9160 = some suffix9160 := by decide +kernel

private theorem ok_root_10_7_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_9.r T3_10.l T4_7.r T5_1.l suffix9160 = some suffix9295 := by decide +kernel

private theorem ok_root_10_7_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_9.r T3_10.l T4_7.r T5_1.r suffix9295 = some suffix9296 := by decide +kernel

private theorem ok_root_10_7_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_9.r T3_10.r T4_7.l T5_1.l suffix9296 = some suffix9297 := by decide +kernel

private theorem ok_root_10_7_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_9.r T3_10.r T4_7.l T5_1.r suffix9297 = some suffix9298 := by decide +kernel

private theorem ok_root_10_7_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_9.r T3_10.r T4_7.r T5_1.l suffix9298 = some suffix9419 := by decide +kernel

private theorem ok_root_10_7_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_9.r T3_10.r T4_7.r T5_1.r suffix9419 = some suffix9420 := by decide +kernel

private theorem ok_root_10_7_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_10.v).add T4_7.v).add T5_1.v) T1_3 T2_9 T3_10 T4_7 T5_1 suffix7581 = some suffix9420 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_9 T3_10 T4_7 T5_1 suffix7582 = some suffix9420
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9134)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7848)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7716)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7628)
            · exact ok_root_10_7_1_b0
            · exact ok_root_10_7_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7715)
            · exact ok_root_10_7_1_b2
            · exact ok_root_10_7_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7766)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7765)
            · exact ok_root_10_7_1_b4
            · exact ok_root_10_7_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7847)
            · exact ok_root_10_7_1_b6
            · exact ok_root_10_7_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8525)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8088)
            · exact ok_root_10_7_1_b8
            · exact ok_root_10_7_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8524)
            · exact ok_root_10_7_1_b10
            · exact ok_root_10_7_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8700)
            · exact ok_root_10_7_1_b12
            · exact ok_root_10_7_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9117)
            · exact ok_root_10_7_1_b14
            · exact ok_root_10_7_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9153)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9142)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9135)
            · exact ok_root_10_7_1_b16
            · exact ok_root_10_7_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9141)
            · exact ok_root_10_7_1_b18
            · exact ok_root_10_7_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9143)
            · exact ok_root_10_7_1_b20
            · exact ok_root_10_7_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9152)
            · exact ok_root_10_7_1_b22
            · exact ok_root_10_7_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9296)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9160)
            · exact ok_root_10_7_1_b24
            · exact ok_root_10_7_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9295)
            · exact ok_root_10_7_1_b26
            · exact ok_root_10_7_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9297)
            · exact ok_root_10_7_1_b28
            · exact ok_root_10_7_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9419)
            · exact ok_root_10_7_1_b30
            · exact ok_root_10_7_1_b31

private theorem ok_root_10_7_2 : run_root_10_7 T5_2 suffix9420 = some suffix9423 := by decide +kernel

private theorem ok_root_10_7_3 : run_root_10_7 T5_3 suffix9423 = some suffix9423 := by decide +kernel

private theorem ok_root_10_7_4 : run_root_10_7 T5_4 suffix9423 = some suffix9423 := by decide +kernel

private theorem ok_root_10_7_5 : run_root_10_7 T5_5 suffix9423 = some suffix9423 := by decide +kernel

private theorem ok_root_10_7_6 : run_root_10_7 T5_6 suffix9423 = some suffix9423 := by decide +kernel

private theorem ok_root_10_7_7 : run_root_10_7 T5_7 suffix9423 = some suffix9423 := by decide +kernel

private theorem ok_root_10_7_8 : run_root_10_7 T5_8 suffix9423 = some suffix9423 := by decide +kernel

private theorem ok_root_10_7_9 : run_root_10_7 T5_9 suffix9423 = some suffix9423 := by decide +kernel

private theorem ok_root_10_7_10 : run_root_10_7 T5_10 suffix9423 = some suffix9423 := by decide +kernel

private theorem ok_root_10_7_11 : run_root_10_7 T5_11 suffix9423 = some suffix9432 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix2818 = some suffix9432 := by
  have h12 : allH [] run_root_10_7 suffix9432 = some suffix9432 := rfl
  have h11 := prepend (f := run_root_10_7) ok_root_10_7_11 h12
  have h10 := prepend (f := run_root_10_7) ok_root_10_7_10 h11
  have h9 := prepend (f := run_root_10_7) ok_root_10_7_9 h10
  have h8 := prepend (f := run_root_10_7) ok_root_10_7_8 h9
  have h7 := prepend (f := run_root_10_7) ok_root_10_7_7 h8
  have h6 := prepend (f := run_root_10_7) ok_root_10_7_6 h7
  have h5 := prepend (f := run_root_10_7) ok_root_10_7_5 h6
  have h4 := prepend (f := run_root_10_7) ok_root_10_7_4 h5
  have h3 := prepend (f := run_root_10_7) ok_root_10_7_3 h4
  have h2 := prepend (f := run_root_10_7) ok_root_10_7_2 h3
  have h1 := prepend (f := run_root_10_7) ok_root_10_7_1 h2
  have h0 := prepend (f := run_root_10_7) ok_root_10_7_0 h1
  exact h0

private noncomputable def run_root_10_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_10.v).add T4_8.v).add v.v) T1_3 T2_9 T3_10 T4_8 v

private theorem ok_root_10_8_0 : run_root_10_8 T5_0 suffix9432 = some suffix9535 := by decide +kernel

private theorem ok_root_10_8_1 : run_root_10_8 T5_1 suffix9535 = some suffix9697 := by decide +kernel

private theorem ok_root_10_8_2 : run_root_10_8 T5_2 suffix9697 = some suffix9701 := by decide +kernel

private theorem ok_root_10_8_3 : run_root_10_8 T5_3 suffix9701 = some suffix9702 := by decide +kernel

private theorem ok_root_10_8_4 : run_root_10_8 T5_4 suffix9702 = some suffix9702 := by decide +kernel

private theorem ok_root_10_8_5 : run_root_10_8 T5_5 suffix9702 = some suffix9702 := by decide +kernel

private theorem ok_root_10_8_6 : run_root_10_8 T5_6 suffix9702 = some suffix9702 := by decide +kernel

private theorem ok_root_10_8_7 : run_root_10_8 T5_7 suffix9702 = some suffix9702 := by decide +kernel

private theorem ok_root_10_8_8 : run_root_10_8 T5_8 suffix9702 = some suffix9702 := by decide +kernel

private theorem ok_root_10_8_9 : run_root_10_8 T5_9 suffix9702 = some suffix9702 := by decide +kernel

private theorem ok_root_10_8_10 : run_root_10_8 T5_10 suffix9702 = some suffix9702 := by decide +kernel

private theorem ok_root_10_8_11 : run_root_10_8 T5_11 suffix9702 = some suffix9703 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix9432 = some suffix9703 := by
  have h12 : allH [] run_root_10_8 suffix9703 = some suffix9703 := rfl
  have h11 := prepend (f := run_root_10_8) ok_root_10_8_11 h12
  have h10 := prepend (f := run_root_10_8) ok_root_10_8_10 h11
  have h9 := prepend (f := run_root_10_8) ok_root_10_8_9 h10
  have h8 := prepend (f := run_root_10_8) ok_root_10_8_8 h9
  have h7 := prepend (f := run_root_10_8) ok_root_10_8_7 h8
  have h6 := prepend (f := run_root_10_8) ok_root_10_8_6 h7
  have h5 := prepend (f := run_root_10_8) ok_root_10_8_5 h6
  have h4 := prepend (f := run_root_10_8) ok_root_10_8_4 h5
  have h3 := prepend (f := run_root_10_8) ok_root_10_8_3 h4
  have h2 := prepend (f := run_root_10_8) ok_root_10_8_2 h3
  have h1 := prepend (f := run_root_10_8) ok_root_10_8_1 h2
  have h0 := prepend (f := run_root_10_8) ok_root_10_8_0 h1
  exact h0

private theorem ok_root_10_9 : run_root_10 T4_9 suffix9703 = some suffix9708 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix9708 = some suffix9710 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix9710 = some suffix9710 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix2758 = some suffix9710 := by
  have h12 : allH [] run_root_10 suffix9710 = some suffix9710 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix9710 = some suffix9756 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_3.v).add T2_9.v) T1_3 T2_9 L3 L4 L5 suffix0 = some suffix9756 := by
  have h12 : allH [] run_root suffix9756 = some suffix9756 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_9 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_09

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_3_9 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_9 L3 L4 L5 hs_3_9 = true := by
  rw [Replay03_09.original]
  exact Replay03_09.checked
#print axioms sub2_3_9
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_3_9 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
