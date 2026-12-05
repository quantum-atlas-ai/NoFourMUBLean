import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell07_11
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_11.v).add v.v) T1_7 T2_11 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix22 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix22 = some suffix77 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_11.v).add T3_2.v).add v.v) T1_7 T2_11 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix77 = some suffix80 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix80 = some suffix82 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix82 = some suffix110 := by decide +kernel

private noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_11.v).add T3_2.v).add T4_3.v).add v.v) T1_7 T2_11 T3_2 T4_3 v

private theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix110 = some suffix115 := by decide +kernel

private theorem ok_root_2_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.l T3_2.l T4_3.l T5_2.l suffix116 = some suffix123 := by decide +kernel

private theorem ok_root_2_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.l T3_2.l T4_3.l T5_2.r suffix123 = some suffix196 := by decide +kernel

private theorem ok_root_2_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.l T3_2.l T4_3.r T5_2.l suffix196 = some suffix200 := by decide +kernel

private theorem ok_root_2_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.l T3_2.l T4_3.r T5_2.r suffix200 = some suffix264 := by decide +kernel

private theorem ok_root_2_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.l T3_2.r T4_3.l T5_2.l suffix264 = some suffix267 := by decide +kernel

private theorem ok_root_2_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.l T3_2.r T4_3.l T5_2.r suffix267 = some suffix276 := by decide +kernel

private theorem ok_root_2_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.l T3_2.r T4_3.r T5_2.l suffix276 = some suffix277 := by decide +kernel

private theorem ok_root_2_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.l T3_2.r T4_3.r T5_2.r suffix277 = some suffix294 := by decide +kernel

private theorem ok_root_2_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.r T3_2.l T4_3.l T5_2.l suffix294 = some suffix385 := by decide +kernel

private theorem ok_root_2_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.r T3_2.l T4_3.l T5_2.r suffix385 = some suffix586 := by decide +kernel

private theorem ok_root_2_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.r T3_2.l T4_3.r T5_2.l suffix586 = some suffix603 := by decide +kernel

private theorem ok_root_2_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.r T3_2.l T4_3.r T5_2.r suffix603 = some suffix857 := by decide +kernel

private theorem ok_root_2_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.r T3_2.r T4_3.l T5_2.l suffix857 = some suffix939 := by decide +kernel

private theorem ok_root_2_3_2_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.l suffix940 = some suffix941 := by decide +kernel

private theorem ok_root_2_3_2_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.r suffix941 = some suffix942 := by decide +kernel

private theorem ok_root_2_3_2_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.l suffix942 = some suffix975 := by decide +kernel

private theorem ok_root_2_3_2_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.r suffix975 = some suffix1007 := by decide +kernel

private theorem ok_root_2_3_2_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.l suffix1007 = some suffix1008 := by decide +kernel

private theorem ok_root_2_3_2_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.r suffix1008 = some suffix1009 := by decide +kernel

private theorem ok_root_2_3_2_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.l suffix1009 = some suffix1010 := by decide +kernel

private theorem ok_root_2_3_2_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.r suffix1010 = some suffix1011 := by decide +kernel

private theorem ok_root_2_3_2_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.l suffix1011 = some suffix1012 := by decide +kernel

private theorem ok_root_2_3_2_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.r suffix1012 = some suffix1013 := by decide +kernel

private theorem ok_root_2_3_2_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.l suffix1013 = some suffix1046 := by decide +kernel

private theorem ok_root_2_3_2_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.r suffix1046 = some suffix1079 := by decide +kernel

private theorem ok_root_2_3_2_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.l suffix1079 = some suffix1080 := by decide +kernel

private theorem ok_root_2_3_2_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.r suffix1080 = some suffix1081 := by decide +kernel

private theorem ok_root_2_3_2_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.l suffix1081 = some suffix1114 := by decide +kernel

private theorem ok_root_2_3_2_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.r suffix1114 = some suffix1146 := by decide +kernel

private theorem ok_root_2_3_2_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.l suffix1146 = some suffix1147 := by decide +kernel

private theorem ok_root_2_3_2_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.r suffix1147 = some suffix1148 := by decide +kernel

private theorem ok_root_2_3_2_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.l suffix1148 = some suffix1149 := by decide +kernel

private theorem ok_root_2_3_2_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.r suffix1149 = some suffix1150 := by decide +kernel

private theorem ok_root_2_3_2_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.l suffix1150 = some suffix1150 := by decide +kernel

private theorem ok_root_2_3_2_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.r suffix1150 = some suffix1150 := by decide +kernel

private theorem ok_root_2_3_2_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.l suffix1150 = some suffix1151 := by decide +kernel

private theorem ok_root_2_3_2_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.r suffix1151 = some suffix1152 := by decide +kernel

private theorem ok_root_2_3_2_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.l suffix1152 = some suffix1153 := by decide +kernel

private theorem ok_root_2_3_2_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.r suffix1153 = some suffix1154 := by decide +kernel

private theorem ok_root_2_3_2_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.l suffix1154 = some suffix1181 := by decide +kernel

private theorem ok_root_2_3_2_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.r suffix1181 = some suffix1206 := by decide +kernel

private theorem ok_root_2_3_2_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.l suffix1206 = some suffix1207 := by decide +kernel

private theorem ok_root_2_3_2_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.r suffix1207 = some suffix1207 := by decide +kernel

private theorem ok_root_2_3_2_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.l suffix1207 = some suffix1227 := by decide +kernel

private theorem ok_root_2_3_2_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.r suffix1227 = some suffix1228 := by decide +kernel

private theorem ok_root_2_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.r T3_2.r T4_3.l T5_2.r suffix939 = some suffix1228 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_11.r T3_2.r T4_3.l T5_2.r suffix940 = some suffix1228
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1011)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1007)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix941)
            · exact ok_root_2_3_2_b13_b0
            · exact ok_root_2_3_2_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix975)
            · exact ok_root_2_3_2_b13_b2
            · exact ok_root_2_3_2_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1008)
            · exact ok_root_2_3_2_b13_b4
            · exact ok_root_2_3_2_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1010)
            · exact ok_root_2_3_2_b13_b6
            · exact ok_root_2_3_2_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1012)
            · exact ok_root_2_3_2_b13_b8
            · exact ok_root_2_3_2_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
            · exact ok_root_2_3_2_b13_b10
            · exact ok_root_2_3_2_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1080)
            · exact ok_root_2_3_2_b13_b12
            · exact ok_root_2_3_2_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1114)
            · exact ok_root_2_3_2_b13_b14
            · exact ok_root_2_3_2_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1147)
            · exact ok_root_2_3_2_b13_b16
            · exact ok_root_2_3_2_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1149)
            · exact ok_root_2_3_2_b13_b18
            · exact ok_root_2_3_2_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
            · exact ok_root_2_3_2_b13_b20
            · exact ok_root_2_3_2_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1151)
            · exact ok_root_2_3_2_b13_b22
            · exact ok_root_2_3_2_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1153)
            · exact ok_root_2_3_2_b13_b24
            · exact ok_root_2_3_2_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
            · exact ok_root_2_3_2_b13_b26
            · exact ok_root_2_3_2_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
            · exact ok_root_2_3_2_b13_b28
            · exact ok_root_2_3_2_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1227)
            · exact ok_root_2_3_2_b13_b30
            · exact ok_root_2_3_2_b13_b31

private theorem ok_root_2_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.r T3_2.r T4_3.r T5_2.l suffix1228 = some suffix1303 := by decide +kernel

private theorem ok_root_2_3_2_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.l T5_2.r.l suffix1304 = some suffix1337 := by decide +kernel

private theorem ok_root_2_3_2_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.l T5_2.r.r suffix1337 = some suffix1370 := by decide +kernel

private theorem ok_root_2_3_2_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.r T5_2.r.l suffix1370 = some suffix1402 := by decide +kernel

private theorem ok_root_2_3_2_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.r T5_2.r.r suffix1402 = some suffix1435 := by decide +kernel

private theorem ok_root_2_3_2_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.l T5_2.r.l suffix1435 = some suffix1467 := by decide +kernel

private theorem ok_root_2_3_2_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.l T5_2.r.r suffix1467 = some suffix1500 := by decide +kernel

private theorem ok_root_2_3_2_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.r T5_2.r.l suffix1500 = some suffix1532 := by decide +kernel

private theorem ok_root_2_3_2_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.r T5_2.r.r suffix1532 = some suffix1565 := by decide +kernel

private theorem ok_root_2_3_2_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.l T5_2.r.l suffix1565 = some suffix1598 := by decide +kernel

private theorem ok_root_2_3_2_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.l T5_2.r.r suffix1598 = some suffix1631 := by decide +kernel

private theorem ok_root_2_3_2_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.r T5_2.r.l suffix1631 = some suffix1662 := by decide +kernel

private theorem ok_root_2_3_2_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.r T5_2.r.r suffix1662 = some suffix1695 := by decide +kernel

private theorem ok_root_2_3_2_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.r.l T5_2.r.l suffix1695 = some suffix1728 := by decide +kernel

private theorem ok_root_2_3_2_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.r.l T5_2.r.r suffix1728 = some suffix1761 := by decide +kernel

private theorem ok_root_2_3_2_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.r.r T5_2.r.l suffix1761 = some suffix1794 := by decide +kernel

private theorem ok_root_2_3_2_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.r.r T5_2.r.r suffix1794 = some suffix1827 := by decide +kernel

private theorem ok_root_2_3_2_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.r.l T5_2.r.l suffix1827 = some suffix1828 := by decide +kernel

private theorem ok_root_2_3_2_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.r.l T5_2.r.r suffix1828 = some suffix1853 := by decide +kernel

private theorem ok_root_2_3_2_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.r.r T5_2.r.l suffix1853 = some suffix1854 := by decide +kernel

private theorem ok_root_2_3_2_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.r.r T5_2.r.r suffix1854 = some suffix1855 := by decide +kernel

private theorem ok_root_2_3_2_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.r.l T5_2.r.l suffix1855 = some suffix1856 := by decide +kernel

private theorem ok_root_2_3_2_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.r.l T5_2.r.r suffix1856 = some suffix1857 := by decide +kernel

private theorem ok_root_2_3_2_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.r.r T5_2.r.l suffix1857 = some suffix1858 := by decide +kernel

private theorem ok_root_2_3_2_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.r.r T5_2.r.r suffix1858 = some suffix1859 := by decide +kernel

private theorem ok_root_2_3_2_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.r.l T5_2.r.l suffix1859 = some suffix1890 := by decide +kernel

private theorem ok_root_2_3_2_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.r.l T5_2.r.r suffix1890 = some suffix1923 := by decide +kernel

private theorem ok_root_2_3_2_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.r.r T5_2.r.l suffix1923 = some suffix1940 := by decide +kernel

private theorem ok_root_2_3_2_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.r.r T5_2.r.r suffix1940 = some suffix1973 := by decide +kernel

private theorem ok_root_2_3_2_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.r.l T5_2.r.l suffix1973 = some suffix2005 := by decide +kernel

private theorem ok_root_2_3_2_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.r.l T5_2.r.r suffix2005 = some suffix2038 := by decide +kernel

private theorem ok_root_2_3_2_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.r.r T5_2.r.l suffix2038 = some suffix2069 := by decide +kernel

private theorem ok_root_2_3_2_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.r.r T5_2.r.r suffix2069 = some suffix2102 := by decide +kernel

private theorem ok_root_2_3_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.r T3_2.r T4_3.r T5_2.r suffix1303 = some suffix2102 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_11.r T3_2.r T4_3.r T5_2.r suffix1304 = some suffix2102
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1565)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1435)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1337)
            · exact ok_root_2_3_2_b15_b0
            · exact ok_root_2_3_2_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1402)
            · exact ok_root_2_3_2_b15_b2
            · exact ok_root_2_3_2_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
            · exact ok_root_2_3_2_b15_b4
            · exact ok_root_2_3_2_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1532)
            · exact ok_root_2_3_2_b15_b6
            · exact ok_root_2_3_2_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
            · exact ok_root_2_3_2_b15_b8
            · exact ok_root_2_3_2_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
            · exact ok_root_2_3_2_b15_b10
            · exact ok_root_2_3_2_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
            · exact ok_root_2_3_2_b15_b12
            · exact ok_root_2_3_2_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
            · exact ok_root_2_3_2_b15_b14
            · exact ok_root_2_3_2_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1859)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1855)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
            · exact ok_root_2_3_2_b15_b16
            · exact ok_root_2_3_2_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
            · exact ok_root_2_3_2_b15_b18
            · exact ok_root_2_3_2_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1856)
            · exact ok_root_2_3_2_b15_b20
            · exact ok_root_2_3_2_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1858)
            · exact ok_root_2_3_2_b15_b22
            · exact ok_root_2_3_2_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1890)
            · exact ok_root_2_3_2_b15_b24
            · exact ok_root_2_3_2_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1940)
            · exact ok_root_2_3_2_b15_b26
            · exact ok_root_2_3_2_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2005)
            · exact ok_root_2_3_2_b15_b28
            · exact ok_root_2_3_2_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
            · exact ok_root_2_3_2_b15_b30
            · exact ok_root_2_3_2_b15_b31

private theorem ok_root_2_3_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_11.l T3_2.l T4_3.l T5_2.l suffix2102 = some suffix2102 := by decide +kernel

private theorem ok_root_2_3_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_11.l T3_2.l T4_3.l T5_2.r suffix2102 = some suffix2103 := by decide +kernel

private theorem ok_root_2_3_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_11.l T3_2.l T4_3.r T5_2.l suffix2103 = some suffix2103 := by decide +kernel

private theorem ok_root_2_3_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_11.l T3_2.l T4_3.r T5_2.r suffix2103 = some suffix2104 := by decide +kernel

private theorem ok_root_2_3_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_11.l T3_2.r T4_3.l T5_2.l suffix2104 = some suffix2104 := by decide +kernel

private theorem ok_root_2_3_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_11.l T3_2.r T4_3.l T5_2.r suffix2104 = some suffix2104 := by decide +kernel

private theorem ok_root_2_3_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_11.l T3_2.r T4_3.r T5_2.l suffix2104 = some suffix2104 := by decide +kernel

private theorem ok_root_2_3_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_11.l T3_2.r T4_3.r T5_2.r suffix2104 = some suffix2105 := by decide +kernel

private theorem ok_root_2_3_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_11.r T3_2.l T4_3.l T5_2.l suffix2105 = some suffix2106 := by decide +kernel

private theorem ok_root_2_3_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_11.r T3_2.l T4_3.l T5_2.r suffix2106 = some suffix2109 := by decide +kernel

private theorem ok_root_2_3_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_11.r T3_2.l T4_3.r T5_2.l suffix2109 = some suffix2109 := by decide +kernel

private theorem ok_root_2_3_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_11.r T3_2.l T4_3.r T5_2.r suffix2109 = some suffix2110 := by decide +kernel

private theorem ok_root_2_3_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_11.r T3_2.r T4_3.l T5_2.l suffix2110 = some suffix2112 := by decide +kernel

private theorem ok_root_2_3_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_11.r T3_2.r T4_3.l T5_2.r suffix2112 = some suffix2117 := by decide +kernel

private theorem ok_root_2_3_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_11.r T3_2.r T4_3.r T5_2.l suffix2117 = some suffix2120 := by decide +kernel

private theorem ok_root_2_3_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_11.r T3_2.r T4_3.r T5_2.r suffix2120 = some suffix2133 := by decide +kernel

private theorem ok_root_2_3_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_11.v).add T3_2.v).add T4_3.v).add T5_2.v) T1_7 T2_11 T3_2 T4_3 T5_2 suffix115 = some suffix2133 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_11 T3_2 T4_3 T5_2 suffix116 = some suffix2133
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2102)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix294)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix123)
            · exact ok_root_2_3_2_b0
            · exact ok_root_2_3_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix200)
            · exact ok_root_2_3_2_b2
            · exact ok_root_2_3_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix267)
            · exact ok_root_2_3_2_b4
            · exact ok_root_2_3_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix277)
            · exact ok_root_2_3_2_b6
            · exact ok_root_2_3_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix857)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
            · exact ok_root_2_3_2_b8
            · exact ok_root_2_3_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix603)
            · exact ok_root_2_3_2_b10
            · exact ok_root_2_3_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix939)
            · exact ok_root_2_3_2_b12
            · exact ok_root_2_3_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1303)
            · exact ok_root_2_3_2_b14
            · exact ok_root_2_3_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2105)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2102)
            · exact ok_root_2_3_2_b16
            · exact ok_root_2_3_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2103)
            · exact ok_root_2_3_2_b18
            · exact ok_root_2_3_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2104)
            · exact ok_root_2_3_2_b20
            · exact ok_root_2_3_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2104)
            · exact ok_root_2_3_2_b22
            · exact ok_root_2_3_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2110)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
            · exact ok_root_2_3_2_b24
            · exact ok_root_2_3_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
            · exact ok_root_2_3_2_b26
            · exact ok_root_2_3_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2112)
            · exact ok_root_2_3_2_b28
            · exact ok_root_2_3_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_2_3_2_b30
            · exact ok_root_2_3_2_b31

private theorem ok_root_2_3_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_11.l T3_2.l T4_3.l T5_3.l suffix2134 = some suffix2137 := by decide +kernel

private theorem ok_root_2_3_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_11.l T3_2.l T4_3.l T5_3.r suffix2137 = some suffix2137 := by decide +kernel

private theorem ok_root_2_3_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_11.l T3_2.l T4_3.r T5_3.l suffix2137 = some suffix2149 := by decide +kernel

private theorem ok_root_2_3_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_11.l T3_2.l T4_3.r T5_3.r suffix2149 = some suffix2150 := by decide +kernel

private theorem ok_root_2_3_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_11.l T3_2.r T4_3.l T5_3.l suffix2150 = some suffix2151 := by decide +kernel

private theorem ok_root_2_3_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_11.l T3_2.r T4_3.l T5_3.r suffix2151 = some suffix2151 := by decide +kernel

private theorem ok_root_2_3_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_11.l T3_2.r T4_3.r T5_3.l suffix2151 = some suffix2164 := by decide +kernel

private theorem ok_root_2_3_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_11.l T3_2.r T4_3.r T5_3.r suffix2164 = some suffix2165 := by decide +kernel

private theorem ok_root_2_3_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_11.r T3_2.l T4_3.l T5_3.l suffix2165 = some suffix2177 := by decide +kernel

private theorem ok_root_2_3_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_11.r T3_2.l T4_3.l T5_3.r suffix2177 = some suffix2178 := by decide +kernel

private theorem ok_root_2_3_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_11.r T3_2.l T4_3.r T5_3.l suffix2178 = some suffix2281 := by decide +kernel

private theorem ok_root_2_3_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_11.r T3_2.l T4_3.r T5_3.r suffix2281 = some suffix2284 := by decide +kernel

private theorem ok_root_2_3_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_11.r T3_2.r T4_3.l T5_3.l suffix2284 = some suffix2297 := by decide +kernel

private theorem ok_root_2_3_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_11.r T3_2.r T4_3.l T5_3.r suffix2297 = some suffix2298 := by decide +kernel

private theorem ok_root_2_3_3_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.l T5_3.l.l suffix2299 = some suffix2332 := by decide +kernel

private theorem ok_root_2_3_3_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.l T5_3.l.r suffix2332 = some suffix2333 := by decide +kernel

private theorem ok_root_2_3_3_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.r T5_3.l.l suffix2333 = some suffix2366 := by decide +kernel

private theorem ok_root_2_3_3_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_3.r.r T5_3.l.r suffix2366 = some suffix2367 := by decide +kernel

private theorem ok_root_2_3_3_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.l T5_3.l.l suffix2367 = some suffix2394 := by decide +kernel

private theorem ok_root_2_3_3_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.l T5_3.l.r suffix2394 = some suffix2395 := by decide +kernel

private theorem ok_root_2_3_3_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.r T5_3.l.l suffix2395 = some suffix2428 := by decide +kernel

private theorem ok_root_2_3_3_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_3.r.r T5_3.l.r suffix2428 = some suffix2429 := by decide +kernel

private theorem ok_root_2_3_3_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.l T5_3.l.l suffix2429 = some suffix2462 := by decide +kernel

private theorem ok_root_2_3_3_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.l T5_3.l.r suffix2462 = some suffix2463 := by decide +kernel

private theorem ok_root_2_3_3_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.r T5_3.l.l suffix2463 = some suffix2496 := by decide +kernel

private theorem ok_root_2_3_3_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_3.r.r T5_3.l.r suffix2496 = some suffix2526 := by decide +kernel

private theorem ok_root_2_3_3_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.r.l T5_3.l.l suffix2526 = some suffix2559 := by decide +kernel

private theorem ok_root_2_3_3_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.r.l T5_3.l.r suffix2559 = some suffix2560 := by decide +kernel

private theorem ok_root_2_3_3_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.r.r T5_3.l.l suffix2560 = some suffix2593 := by decide +kernel

private theorem ok_root_2_3_3_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_3.r.r T5_3.l.r suffix2593 = some suffix2626 := by decide +kernel

private theorem ok_root_2_3_3_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.r.l T5_3.l.l suffix2626 = some suffix2627 := by decide +kernel

private theorem ok_root_2_3_3_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.r.l T5_3.l.r suffix2627 = some suffix2628 := by decide +kernel

private theorem ok_root_2_3_3_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.r.r T5_3.l.l suffix2628 = some suffix2629 := by decide +kernel

private theorem ok_root_2_3_3_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_3.r.r T5_3.l.r suffix2629 = some suffix2630 := by decide +kernel

private theorem ok_root_2_3_3_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.r.l T5_3.l.l suffix2630 = some suffix2631 := by decide +kernel

private theorem ok_root_2_3_3_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.r.l T5_3.l.r suffix2631 = some suffix2632 := by decide +kernel

private theorem ok_root_2_3_3_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.r.r T5_3.l.l suffix2632 = some suffix2633 := by decide +kernel

private theorem ok_root_2_3_3_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_3.r.r T5_3.l.r suffix2633 = some suffix2634 := by decide +kernel

private theorem ok_root_2_3_3_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.r.l T5_3.l.l suffix2634 = some suffix2635 := by decide +kernel

private theorem ok_root_2_3_3_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.r.l T5_3.l.r suffix2635 = some suffix2636 := by decide +kernel

private theorem ok_root_2_3_3_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.r.r T5_3.l.l suffix2636 = some suffix2666 := by decide +kernel

private theorem ok_root_2_3_3_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_3.r.r T5_3.l.r suffix2666 = some suffix2667 := by decide +kernel

private theorem ok_root_2_3_3_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.r.l T5_3.l.l suffix2667 = some suffix2668 := by decide +kernel

private theorem ok_root_2_3_3_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.r.l T5_3.l.r suffix2668 = some suffix2669 := by decide +kernel

private theorem ok_root_2_3_3_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.r.r T5_3.l.l suffix2669 = some suffix2702 := by decide +kernel

private theorem ok_root_2_3_3_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_3.r.r T5_3.l.r suffix2702 = some suffix2703 := by decide +kernel

private theorem ok_root_2_3_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_11.r T3_2.r T4_3.r T5_3.l suffix2298 = some suffix2703 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_11.r T3_2.r T4_3.r T5_3.l suffix2299 = some suffix2703
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2626)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2332)
            · exact ok_root_2_3_3_b14_b0
            · exact ok_root_2_3_3_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
            · exact ok_root_2_3_3_b14_b2
            · exact ok_root_2_3_3_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2394)
            · exact ok_root_2_3_3_b14_b4
            · exact ok_root_2_3_3_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2428)
            · exact ok_root_2_3_3_b14_b6
            · exact ok_root_2_3_3_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2526)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
            · exact ok_root_2_3_3_b14_b8
            · exact ok_root_2_3_3_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
            · exact ok_root_2_3_3_b14_b10
            · exact ok_root_2_3_3_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2559)
            · exact ok_root_2_3_3_b14_b12
            · exact ok_root_2_3_3_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2593)
            · exact ok_root_2_3_3_b14_b14
            · exact ok_root_2_3_3_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2628)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2627)
            · exact ok_root_2_3_3_b14_b16
            · exact ok_root_2_3_3_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2629)
            · exact ok_root_2_3_3_b14_b18
            · exact ok_root_2_3_3_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
            · exact ok_root_2_3_3_b14_b20
            · exact ok_root_2_3_3_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2633)
            · exact ok_root_2_3_3_b14_b22
            · exact ok_root_2_3_3_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2667)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2635)
            · exact ok_root_2_3_3_b14_b24
            · exact ok_root_2_3_3_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
            · exact ok_root_2_3_3_b14_b26
            · exact ok_root_2_3_3_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2668)
            · exact ok_root_2_3_3_b14_b28
            · exact ok_root_2_3_3_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2702)
            · exact ok_root_2_3_3_b14_b30
            · exact ok_root_2_3_3_b14_b31

private theorem ok_root_2_3_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_11.r T3_2.r T4_3.r T5_3.r suffix2703 = some suffix2712 := by decide +kernel

private theorem ok_root_2_3_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_11.l T3_2.l T4_3.l T5_3.l suffix2712 = some suffix2712 := by decide +kernel

private theorem ok_root_2_3_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_11.l T3_2.l T4_3.l T5_3.r suffix2712 = some suffix2712 := by decide +kernel

private theorem ok_root_2_3_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_11.l T3_2.l T4_3.r T5_3.l suffix2712 = some suffix2713 := by decide +kernel

private theorem ok_root_2_3_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_11.l T3_2.l T4_3.r T5_3.r suffix2713 = some suffix2713 := by decide +kernel

private theorem ok_root_2_3_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_11.l T3_2.r T4_3.l T5_3.l suffix2713 = some suffix2713 := by decide +kernel

private theorem ok_root_2_3_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_11.l T3_2.r T4_3.l T5_3.r suffix2713 = some suffix2713 := by decide +kernel

private theorem ok_root_2_3_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_11.l T3_2.r T4_3.r T5_3.l suffix2713 = some suffix2714 := by decide +kernel

private theorem ok_root_2_3_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_11.l T3_2.r T4_3.r T5_3.r suffix2714 = some suffix2714 := by decide +kernel

private theorem ok_root_2_3_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_11.r T3_2.l T4_3.l T5_3.l suffix2714 = some suffix2715 := by decide +kernel

private theorem ok_root_2_3_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_11.r T3_2.l T4_3.l T5_3.r suffix2715 = some suffix2715 := by decide +kernel

private theorem ok_root_2_3_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_11.r T3_2.l T4_3.r T5_3.l suffix2715 = some suffix2716 := by decide +kernel

private theorem ok_root_2_3_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_11.r T3_2.l T4_3.r T5_3.r suffix2716 = some suffix2716 := by decide +kernel

private theorem ok_root_2_3_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_11.r T3_2.r T4_3.l T5_3.l suffix2716 = some suffix2717 := by decide +kernel

private theorem ok_root_2_3_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_11.r T3_2.r T4_3.l T5_3.r suffix2717 = some suffix2717 := by decide +kernel

private theorem ok_root_2_3_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_11.r T3_2.r T4_3.r T5_3.l suffix2717 = some suffix2726 := by decide +kernel

private theorem ok_root_2_3_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_11.r T3_2.r T4_3.r T5_3.r suffix2726 = some suffix2727 := by decide +kernel

private theorem ok_root_2_3_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_11.v).add T3_2.v).add T4_3.v).add T5_3.v) T1_7 T2_11 T3_2 T4_3 T5_3 suffix2133 = some suffix2727 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_11 T3_2 T4_3 T5_3 suffix2134 = some suffix2727
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2712)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2165)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
            · exact ok_root_2_3_3_b0
            · exact ok_root_2_3_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2149)
            · exact ok_root_2_3_3_b2
            · exact ok_root_2_3_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2151)
            · exact ok_root_2_3_3_b4
            · exact ok_root_2_3_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
            · exact ok_root_2_3_3_b6
            · exact ok_root_2_3_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2284)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2177)
            · exact ok_root_2_3_3_b8
            · exact ok_root_2_3_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
            · exact ok_root_2_3_3_b10
            · exact ok_root_2_3_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
            · exact ok_root_2_3_3_b12
            · exact ok_root_2_3_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2703)
            · exact ok_root_2_3_3_b14
            · exact ok_root_2_3_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2714)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2713)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2712)
            · exact ok_root_2_3_3_b16
            · exact ok_root_2_3_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2713)
            · exact ok_root_2_3_3_b18
            · exact ok_root_2_3_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2713)
            · exact ok_root_2_3_3_b20
            · exact ok_root_2_3_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2714)
            · exact ok_root_2_3_3_b22
            · exact ok_root_2_3_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2716)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2715)
            · exact ok_root_2_3_3_b24
            · exact ok_root_2_3_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2716)
            · exact ok_root_2_3_3_b26
            · exact ok_root_2_3_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2717)
            · exact ok_root_2_3_3_b28
            · exact ok_root_2_3_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_2_3_3_b30
            · exact ok_root_2_3_3_b31

private theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix2727 = some suffix2728 := by decide +kernel

private theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix2728 = some suffix2728 := by decide +kernel

private theorem ok_root_2_3_6 : run_root_2_3 T5_6 suffix2728 = some suffix2728 := by decide +kernel

private theorem ok_root_2_3_7 : run_root_2_3 T5_7 suffix2728 = some suffix2728 := by decide +kernel

private theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix2728 = some suffix2728 := by decide +kernel

private theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix2728 = some suffix2728 := by decide +kernel

private theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix2728 = some suffix2728 := by decide +kernel

private theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix2728 = some suffix2728 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix110 = some suffix2728 := by
  have h12 : allH [] run_root_2_3 suffix2728 = some suffix2728 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_11.v).add T3_2.v).add T4_4.v).add v.v) T1_7 T2_11 T3_2 T4_4 v

private theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix2728 = some suffix2728 := by decide +kernel

private theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix2728 = some suffix2729 := by decide +kernel

private theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix2729 = some suffix2880 := by decide +kernel

private theorem ok_root_2_4_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_11.l T3_2.l T4_4.l T5_3.l suffix2881 = some suffix2884 := by decide +kernel

private theorem ok_root_2_4_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_11.l T3_2.l T4_4.l T5_3.r suffix2884 = some suffix2885 := by decide +kernel

private theorem ok_root_2_4_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_11.l T3_2.l T4_4.r T5_3.l suffix2885 = some suffix2885 := by decide +kernel

private theorem ok_root_2_4_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_11.l T3_2.l T4_4.r T5_3.r suffix2885 = some suffix2885 := by decide +kernel

private theorem ok_root_2_4_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_11.l T3_2.r T4_4.l T5_3.l suffix2885 = some suffix2897 := by decide +kernel

private theorem ok_root_2_4_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_11.l T3_2.r T4_4.l T5_3.r suffix2897 = some suffix2898 := by decide +kernel

private theorem ok_root_2_4_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_11.l T3_2.r T4_4.r T5_3.l suffix2898 = some suffix2899 := by decide +kernel

private theorem ok_root_2_4_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_11.l T3_2.r T4_4.r T5_3.r suffix2899 = some suffix2900 := by decide +kernel

private theorem ok_root_2_4_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_11.r T3_2.l T4_4.l T5_3.l suffix2900 = some suffix2912 := by decide +kernel

private theorem ok_root_2_4_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_11.r T3_2.l T4_4.l T5_3.r suffix2912 = some suffix2913 := by decide +kernel

private theorem ok_root_2_4_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_11.r T3_2.l T4_4.r T5_3.l suffix2913 = some suffix2914 := by decide +kernel

private theorem ok_root_2_4_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_11.r T3_2.l T4_4.r T5_3.r suffix2914 = some suffix2914 := by decide +kernel

private theorem ok_root_2_4_3_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_4.l.l T5_3.l.l suffix2915 = some suffix2948 := by decide +kernel

private theorem ok_root_2_4_3_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_4.l.l T5_3.l.r suffix2948 = some suffix2949 := by decide +kernel

private theorem ok_root_2_4_3_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_4.l.r T5_3.l.l suffix2949 = some suffix2950 := by decide +kernel

private theorem ok_root_2_4_3_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.l T3_2.r.l T4_4.l.r T5_3.l.r suffix2950 = some suffix2951 := by decide +kernel

private theorem ok_root_2_4_3_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_4.l.l T5_3.l.l suffix2951 = some suffix2984 := by decide +kernel

private theorem ok_root_2_4_3_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_4.l.l T5_3.l.r suffix2984 = some suffix3016 := by decide +kernel

private theorem ok_root_2_4_3_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_4.l.r T5_3.l.l suffix3016 = some suffix3017 := by decide +kernel

private theorem ok_root_2_4_3_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.l T3_2.r.r T4_4.l.r T5_3.l.r suffix3017 = some suffix3042 := by decide +kernel

private theorem ok_root_2_4_3_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_4.l.l T5_3.l.l suffix3042 = some suffix3075 := by decide +kernel

private theorem ok_root_2_4_3_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_4.l.l T5_3.l.r suffix3075 = some suffix3106 := by decide +kernel

private theorem ok_root_2_4_3_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_4.l.r T5_3.l.l suffix3106 = some suffix3107 := by decide +kernel

private theorem ok_root_2_4_3_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.r T3_2.r.l T4_4.l.r T5_3.l.r suffix3107 = some suffix3108 := by decide +kernel

private theorem ok_root_2_4_3_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_4.l.l T5_3.l.l suffix3108 = some suffix3141 := by decide +kernel

private theorem ok_root_2_4_3_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_4.l.l T5_3.l.r suffix3141 = some suffix3174 := by decide +kernel

private theorem ok_root_2_4_3_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_4.l.r T5_3.l.l suffix3174 = some suffix3207 := by decide +kernel

private theorem ok_root_2_4_3_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.r T3_2.r.r T4_4.l.r T5_3.l.r suffix3207 = some suffix3240 := by decide +kernel

private theorem ok_root_2_4_3_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_4.l.l T5_3.l.l suffix3240 = some suffix3241 := by decide +kernel

private theorem ok_root_2_4_3_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_4.l.l T5_3.l.r suffix3241 = some suffix3242 := by decide +kernel

private theorem ok_root_2_4_3_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_4.l.r T5_3.l.l suffix3242 = some suffix3243 := by decide +kernel

private theorem ok_root_2_4_3_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.l T3_2.r.l T4_4.l.r T5_3.l.r suffix3243 = some suffix3244 := by decide +kernel

private theorem ok_root_2_4_3_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_4.l.l T5_3.l.l suffix3244 = some suffix3245 := by decide +kernel

private theorem ok_root_2_4_3_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_4.l.l T5_3.l.r suffix3245 = some suffix3246 := by decide +kernel

private theorem ok_root_2_4_3_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_4.l.r T5_3.l.l suffix3246 = some suffix3247 := by decide +kernel

private theorem ok_root_2_4_3_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.l T3_2.r.r T4_4.l.r T5_3.l.r suffix3247 = some suffix3248 := by decide +kernel

private theorem ok_root_2_4_3_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_4.l.l T5_3.l.l suffix3248 = some suffix3249 := by decide +kernel

private theorem ok_root_2_4_3_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_4.l.l T5_3.l.r suffix3249 = some suffix3250 := by decide +kernel

private theorem ok_root_2_4_3_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_4.l.r T5_3.l.l suffix3250 = some suffix3251 := by decide +kernel

private theorem ok_root_2_4_3_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.r T3_2.r.l T4_4.l.r T5_3.l.r suffix3251 = some suffix3252 := by decide +kernel

private theorem ok_root_2_4_3_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_4.l.l T5_3.l.l suffix3252 = some suffix3285 := by decide +kernel

private theorem ok_root_2_4_3_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_4.l.l T5_3.l.r suffix3285 = some suffix3286 := by decide +kernel

private theorem ok_root_2_4_3_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_4.l.r T5_3.l.l suffix3286 = some suffix3287 := by decide +kernel

private theorem ok_root_2_4_3_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.r T3_2.r.r T4_4.l.r T5_3.l.r suffix3287 = some suffix3288 := by decide +kernel

private theorem ok_root_2_4_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_11.r T3_2.r T4_4.l T5_3.l suffix2914 = some suffix3288 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_11.r T3_2.r T4_4.l T5_3.l suffix2915 = some suffix3288
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3240)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3042)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2948)
            · exact ok_root_2_4_3_b12_b0
            · exact ok_root_2_4_3_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2950)
            · exact ok_root_2_4_3_b12_b2
            · exact ok_root_2_4_3_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2984)
            · exact ok_root_2_4_3_b12_b4
            · exact ok_root_2_4_3_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3017)
            · exact ok_root_2_4_3_b12_b6
            · exact ok_root_2_4_3_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3075)
            · exact ok_root_2_4_3_b12_b8
            · exact ok_root_2_4_3_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3107)
            · exact ok_root_2_4_3_b12_b10
            · exact ok_root_2_4_3_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3141)
            · exact ok_root_2_4_3_b12_b12
            · exact ok_root_2_4_3_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3207)
            · exact ok_root_2_4_3_b12_b14
            · exact ok_root_2_4_3_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3248)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3241)
            · exact ok_root_2_4_3_b12_b16
            · exact ok_root_2_4_3_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3243)
            · exact ok_root_2_4_3_b12_b18
            · exact ok_root_2_4_3_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
            · exact ok_root_2_4_3_b12_b20
            · exact ok_root_2_4_3_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_2_4_3_b12_b22
            · exact ok_root_2_4_3_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3249)
            · exact ok_root_2_4_3_b12_b24
            · exact ok_root_2_4_3_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3251)
            · exact ok_root_2_4_3_b12_b26
            · exact ok_root_2_4_3_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
            · exact ok_root_2_4_3_b12_b28
            · exact ok_root_2_4_3_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3287)
            · exact ok_root_2_4_3_b12_b30
            · exact ok_root_2_4_3_b12_b31

private theorem ok_root_2_4_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_11.r T3_2.r T4_4.l T5_3.r suffix3288 = some suffix3304 := by decide +kernel

private theorem ok_root_2_4_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_11.r T3_2.r T4_4.r T5_3.l suffix3304 = some suffix3318 := by decide +kernel

private theorem ok_root_2_4_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_11.r T3_2.r T4_4.r T5_3.r suffix3318 = some suffix3322 := by decide +kernel

private theorem ok_root_2_4_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_11.l T3_2.l T4_4.l T5_3.l suffix3322 = some suffix3322 := by decide +kernel

private theorem ok_root_2_4_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_11.l T3_2.l T4_4.l T5_3.r suffix3322 = some suffix3322 := by decide +kernel

private theorem ok_root_2_4_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_11.l T3_2.l T4_4.r T5_3.l suffix3322 = some suffix3322 := by decide +kernel

private theorem ok_root_2_4_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_11.l T3_2.l T4_4.r T5_3.r suffix3322 = some suffix3322 := by decide +kernel

private theorem ok_root_2_4_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_11.l T3_2.r T4_4.l T5_3.l suffix3322 = some suffix3323 := by decide +kernel

private theorem ok_root_2_4_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_11.l T3_2.r T4_4.l T5_3.r suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_2_4_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_11.l T3_2.r T4_4.r T5_3.l suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_2_4_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_11.l T3_2.r T4_4.r T5_3.r suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_2_4_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_11.r T3_2.l T4_4.l T5_3.l suffix3323 = some suffix3324 := by decide +kernel

private theorem ok_root_2_4_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_11.r T3_2.l T4_4.l T5_3.r suffix3324 = some suffix3324 := by decide +kernel

private theorem ok_root_2_4_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_11.r T3_2.l T4_4.r T5_3.l suffix3324 = some suffix3324 := by decide +kernel

private theorem ok_root_2_4_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_11.r T3_2.l T4_4.r T5_3.r suffix3324 = some suffix3324 := by decide +kernel

private theorem ok_root_2_4_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_11.r T3_2.r T4_4.l T5_3.l suffix3324 = some suffix3332 := by decide +kernel

private theorem ok_root_2_4_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_11.r T3_2.r T4_4.l T5_3.r suffix3332 = some suffix3333 := by decide +kernel

private theorem ok_root_2_4_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_11.r T3_2.r T4_4.r T5_3.l suffix3333 = some suffix3334 := by decide +kernel

private theorem ok_root_2_4_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_11.r T3_2.r T4_4.r T5_3.r suffix3334 = some suffix3335 := by decide +kernel

private theorem ok_root_2_4_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_11.v).add T3_2.v).add T4_4.v).add T5_3.v) T1_7 T2_11 T3_2 T4_4 T5_3 suffix2880 = some suffix3335 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_11 T3_2 T4_4 T5_3 suffix2881 = some suffix3335
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2884)
            · exact ok_root_2_4_3_b0
            · exact ok_root_2_4_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2885)
            · exact ok_root_2_4_3_b2
            · exact ok_root_2_4_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2897)
            · exact ok_root_2_4_3_b4
            · exact ok_root_2_4_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
            · exact ok_root_2_4_3_b6
            · exact ok_root_2_4_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2912)
            · exact ok_root_2_4_3_b8
            · exact ok_root_2_4_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
            · exact ok_root_2_4_3_b10
            · exact ok_root_2_4_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
            · exact ok_root_2_4_3_b12
            · exact ok_root_2_4_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3318)
            · exact ok_root_2_4_3_b14
            · exact ok_root_2_4_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_2_4_3_b16
            · exact ok_root_2_4_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_2_4_3_b18
            · exact ok_root_2_4_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
            · exact ok_root_2_4_3_b20
            · exact ok_root_2_4_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
            · exact ok_root_2_4_3_b22
            · exact ok_root_2_4_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3324)
            · exact ok_root_2_4_3_b24
            · exact ok_root_2_4_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3324)
            · exact ok_root_2_4_3_b26
            · exact ok_root_2_4_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3332)
            · exact ok_root_2_4_3_b28
            · exact ok_root_2_4_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3334)
            · exact ok_root_2_4_3_b30
            · exact ok_root_2_4_3_b31

private theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix3335 = some suffix3337 := by decide +kernel

private theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix3337 = some suffix3337 := by decide +kernel

private theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix3337 = some suffix3337 := by decide +kernel

private theorem ok_root_2_4_7 : run_root_2_4 T5_7 suffix3337 = some suffix3337 := by decide +kernel

private theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix3337 = some suffix3337 := by decide +kernel

private theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix3337 = some suffix3337 := by decide +kernel

private theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix3337 = some suffix3337 := by decide +kernel

private theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix3337 = some suffix3337 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix2728 = some suffix3337 := by
  have h12 : allH [] run_root_2_4 suffix3337 = some suffix3337 := rfl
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

private theorem ok_root_2_5 : run_root_2 T4_5 suffix3337 = some suffix3340 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix3340 = some suffix3340 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix3340 = some suffix3340 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix3340 = some suffix3340 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix3340 = some suffix3341 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix3341 = some suffix3342 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix3342 = some suffix3344 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix77 = some suffix3344 := by
  have h12 : allH [] run_root_2 suffix3344 = some suffix3344 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_11.v).add T3_3.v).add v.v) T1_7 T2_11 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix3344 = some suffix3344 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix3344 = some suffix3344 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix3344 = some suffix3346 := by decide +kernel

private noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_11.v).add T3_3.v).add T4_3.v).add v.v) T1_7 T2_11 T3_3 T4_3 v

private theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix3346 = some suffix3346 := by decide +kernel

private theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix3346 = some suffix3347 := by decide +kernel

private theorem ok_root_3_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.l T3_3.l T4_3.l T5_2.l suffix3348 = some suffix3348 := by decide +kernel

private theorem ok_root_3_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.l T3_3.l T4_3.l T5_2.r suffix3348 = some suffix3348 := by decide +kernel

private theorem ok_root_3_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.l T3_3.l T4_3.r T5_2.l suffix3348 = some suffix3348 := by decide +kernel

private theorem ok_root_3_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.l T3_3.l T4_3.r T5_2.r suffix3348 = some suffix3351 := by decide +kernel

private theorem ok_root_3_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.l T3_3.r T4_3.l T5_2.l suffix3351 = some suffix3351 := by decide +kernel

private theorem ok_root_3_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.l T3_3.r T4_3.l T5_2.r suffix3351 = some suffix3351 := by decide +kernel

private theorem ok_root_3_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.l T3_3.r T4_3.r T5_2.l suffix3351 = some suffix3351 := by decide +kernel

private theorem ok_root_3_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.l T3_3.r T4_3.r T5_2.r suffix3351 = some suffix3351 := by decide +kernel

private theorem ok_root_3_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.r T3_3.l T4_3.l T5_2.l suffix3351 = some suffix3356 := by decide +kernel

private theorem ok_root_3_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.r T3_3.l T4_3.l T5_2.r suffix3356 = some suffix3365 := by decide +kernel

private theorem ok_root_3_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.r T3_3.l T4_3.r T5_2.l suffix3365 = some suffix3375 := by decide +kernel

private theorem ok_root_3_3_2_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_3.l.l T4_3.r.l T5_2.r.l suffix3376 = some suffix3377 := by decide +kernel

private theorem ok_root_3_3_2_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_3.l.l T4_3.r.l T5_2.r.r suffix3377 = some suffix3378 := by decide +kernel

private theorem ok_root_3_3_2_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_3.l.l T4_3.r.r T5_2.r.l suffix3378 = some suffix3379 := by decide +kernel

private theorem ok_root_3_3_2_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_3.l.l T4_3.r.r T5_2.r.r suffix3379 = some suffix3380 := by decide +kernel

private theorem ok_root_3_3_2_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_3.l.r T4_3.r.l T5_2.r.l suffix3380 = some suffix3381 := by decide +kernel

private theorem ok_root_3_3_2_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_3.l.r T4_3.r.l T5_2.r.r suffix3381 = some suffix3382 := by decide +kernel

private theorem ok_root_3_3_2_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.l T3_3.l.r T4_3.r.r T5_2.r.l suffix3382 = some suffix3383 := by decide +kernel

private theorem ok_root_3_3_2_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.l T3_3.l.r T4_3.r.r T5_2.r.r suffix3383 = some suffix3384 := by decide +kernel

private theorem ok_root_3_3_2_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_3.l.l T4_3.r.l T5_2.r.l suffix3384 = some suffix3417 := by decide +kernel

private theorem ok_root_3_3_2_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_3.l.l T4_3.r.l T5_2.r.r suffix3417 = some suffix3450 := by decide +kernel

private theorem ok_root_3_3_2_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_3.l.l T4_3.r.r T5_2.r.l suffix3450 = some suffix3483 := by decide +kernel

private theorem ok_root_3_3_2_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_3.l.l T4_3.r.r T5_2.r.r suffix3483 = some suffix3516 := by decide +kernel

private theorem ok_root_3_3_2_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_3.l.r T4_3.r.l T5_2.r.l suffix3516 = some suffix3517 := by decide +kernel

private theorem ok_root_3_3_2_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_3.l.r T4_3.r.l T5_2.r.r suffix3517 = some suffix3518 := by decide +kernel

private theorem ok_root_3_3_2_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_11.r.r T3_3.l.r T4_3.r.r T5_2.r.l suffix3518 = some suffix3519 := by decide +kernel

private theorem ok_root_3_3_2_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_11.r.r T3_3.l.r T4_3.r.r T5_2.r.r suffix3519 = some suffix3550 := by decide +kernel

private theorem ok_root_3_3_2_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_3.l.l T4_3.r.l T5_2.r.l suffix3550 = some suffix3551 := by decide +kernel

private theorem ok_root_3_3_2_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_3.l.l T4_3.r.l T5_2.r.r suffix3551 = some suffix3552 := by decide +kernel

private theorem ok_root_3_3_2_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_3.l.l T4_3.r.r T5_2.r.l suffix3552 = some suffix3553 := by decide +kernel

private theorem ok_root_3_3_2_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_3.l.l T4_3.r.r T5_2.r.r suffix3553 = some suffix3554 := by decide +kernel

private theorem ok_root_3_3_2_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_3.l.r T4_3.r.l T5_2.r.l suffix3554 = some suffix3554 := by decide +kernel

private theorem ok_root_3_3_2_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_3.l.r T4_3.r.l T5_2.r.r suffix3554 = some suffix3554 := by decide +kernel

private theorem ok_root_3_3_2_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.l T3_3.l.r T4_3.r.r T5_2.r.l suffix3554 = some suffix3554 := by decide +kernel

private theorem ok_root_3_3_2_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.l T3_3.l.r T4_3.r.r T5_2.r.r suffix3554 = some suffix3554 := by decide +kernel

private theorem ok_root_3_3_2_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_3.l.l T4_3.r.l T5_2.r.l suffix3554 = some suffix3574 := by decide +kernel

private theorem ok_root_3_3_2_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_3.l.l T4_3.r.l T5_2.r.r suffix3574 = some suffix3597 := by decide +kernel

private theorem ok_root_3_3_2_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_3.l.l T4_3.r.r T5_2.r.l suffix3597 = some suffix3620 := by decide +kernel

private theorem ok_root_3_3_2_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_3.l.l T4_3.r.r T5_2.r.r suffix3620 = some suffix3653 := by decide +kernel

private theorem ok_root_3_3_2_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_3.l.r T4_3.r.l T5_2.r.l suffix3653 = some suffix3654 := by decide +kernel

private theorem ok_root_3_3_2_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_3.l.r T4_3.r.l T5_2.r.r suffix3654 = some suffix3655 := by decide +kernel

private theorem ok_root_3_3_2_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_11.r.r T3_3.l.r T4_3.r.r T5_2.r.l suffix3655 = some suffix3656 := by decide +kernel

private theorem ok_root_3_3_2_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_11.r.r T3_3.l.r T4_3.r.r T5_2.r.r suffix3656 = some suffix3657 := by decide +kernel

private theorem ok_root_3_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.r T3_3.l T4_3.r T5_2.r suffix3375 = some suffix3657 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_11.r T3_3.l T4_3.r T5_2.r suffix3376 = some suffix3657
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3550)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3384)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3380)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3377)
            · exact ok_root_3_3_2_b11_b0
            · exact ok_root_3_3_2_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3379)
            · exact ok_root_3_3_2_b11_b2
            · exact ok_root_3_3_2_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3381)
            · exact ok_root_3_3_2_b11_b4
            · exact ok_root_3_3_2_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3383)
            · exact ok_root_3_3_2_b11_b6
            · exact ok_root_3_3_2_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3516)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3417)
            · exact ok_root_3_3_2_b11_b8
            · exact ok_root_3_3_2_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3483)
            · exact ok_root_3_3_2_b11_b10
            · exact ok_root_3_3_2_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3517)
            · exact ok_root_3_3_2_b11_b12
            · exact ok_root_3_3_2_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3519)
            · exact ok_root_3_3_2_b11_b14
            · exact ok_root_3_3_2_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3551)
            · exact ok_root_3_3_2_b11_b16
            · exact ok_root_3_3_2_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3553)
            · exact ok_root_3_3_2_b11_b18
            · exact ok_root_3_3_2_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
            · exact ok_root_3_3_2_b11_b20
            · exact ok_root_3_3_2_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
            · exact ok_root_3_3_2_b11_b22
            · exact ok_root_3_3_2_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
            · exact ok_root_3_3_2_b11_b24
            · exact ok_root_3_3_2_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3620)
            · exact ok_root_3_3_2_b11_b26
            · exact ok_root_3_3_2_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3654)
            · exact ok_root_3_3_2_b11_b28
            · exact ok_root_3_3_2_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3656)
            · exact ok_root_3_3_2_b11_b30
            · exact ok_root_3_3_2_b11_b31

private theorem ok_root_3_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_11.r T3_3.r T4_3.l T5_2.l suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_3_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_11.r T3_3.r T4_3.l T5_2.r suffix3657 = some suffix3657 := by decide +kernel

private theorem ok_root_3_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_11.r T3_3.r T4_3.r T5_2.l suffix3657 = some suffix3658 := by decide +kernel

private theorem ok_root_3_3_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_11.r T3_3.r T4_3.r T5_2.r suffix3658 = some suffix3662 := by decide +kernel

private theorem ok_root_3_3_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_11.l T3_3.l T4_3.l T5_2.l suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_3_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_11.l T3_3.l T4_3.l T5_2.r suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_3_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_11.l T3_3.l T4_3.r T5_2.l suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_3_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_11.l T3_3.l T4_3.r T5_2.r suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_3_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_11.l T3_3.r T4_3.l T5_2.l suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_3_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_11.l T3_3.r T4_3.l T5_2.r suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_3_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_11.l T3_3.r T4_3.r T5_2.l suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_3_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_11.l T3_3.r T4_3.r T5_2.r suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_3_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_11.r T3_3.l T4_3.l T5_2.l suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_3_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_11.r T3_3.l T4_3.l T5_2.r suffix3662 = some suffix3663 := by decide +kernel

private theorem ok_root_3_3_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_11.r T3_3.l T4_3.r T5_2.l suffix3663 = some suffix3664 := by decide +kernel

private theorem ok_root_3_3_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_11.r T3_3.l T4_3.r T5_2.r suffix3664 = some suffix3670 := by decide +kernel

private theorem ok_root_3_3_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_11.r T3_3.r T4_3.l T5_2.l suffix3670 = some suffix3670 := by decide +kernel

private theorem ok_root_3_3_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_11.r T3_3.r T4_3.l T5_2.r suffix3670 = some suffix3670 := by decide +kernel

private theorem ok_root_3_3_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_11.r T3_3.r T4_3.r T5_2.l suffix3670 = some suffix3670 := by decide +kernel

private theorem ok_root_3_3_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_11.r T3_3.r T4_3.r T5_2.r suffix3670 = some suffix3670 := by decide +kernel

private theorem ok_root_3_3_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_11.v).add T3_3.v).add T4_3.v).add T5_2.v) T1_7 T2_11 T3_3 T4_3 T5_2 suffix3347 = some suffix3670 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_11 T3_3 T4_3 T5_2 suffix3348 = some suffix3670
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3348)
            · exact ok_root_3_3_2_b0
            · exact ok_root_3_3_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3348)
            · exact ok_root_3_3_2_b2
            · exact ok_root_3_3_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
            · exact ok_root_3_3_2_b4
            · exact ok_root_3_3_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
            · exact ok_root_3_3_2_b6
            · exact ok_root_3_3_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3657)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3356)
            · exact ok_root_3_3_2_b8
            · exact ok_root_3_3_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3375)
            · exact ok_root_3_3_2_b10
            · exact ok_root_3_3_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3657)
            · exact ok_root_3_3_2_b12
            · exact ok_root_3_3_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3658)
            · exact ok_root_3_3_2_b14
            · exact ok_root_3_3_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
            · exact ok_root_3_3_2_b16
            · exact ok_root_3_3_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
            · exact ok_root_3_3_2_b18
            · exact ok_root_3_3_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
            · exact ok_root_3_3_2_b20
            · exact ok_root_3_3_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
            · exact ok_root_3_3_2_b22
            · exact ok_root_3_3_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
            · exact ok_root_3_3_2_b24
            · exact ok_root_3_3_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3664)
            · exact ok_root_3_3_2_b26
            · exact ok_root_3_3_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_3_3_2_b28
            · exact ok_root_3_3_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_3_3_2_b30
            · exact ok_root_3_3_2_b31

private theorem ok_root_3_3_3 : run_root_3_3 T5_3 suffix3670 = some suffix3792 := by decide +kernel

private theorem ok_root_3_3_4 : run_root_3_3 T5_4 suffix3792 = some suffix3792 := by decide +kernel

private theorem ok_root_3_3_5 : run_root_3_3 T5_5 suffix3792 = some suffix3792 := by decide +kernel

private theorem ok_root_3_3_6 : run_root_3_3 T5_6 suffix3792 = some suffix3792 := by decide +kernel

private theorem ok_root_3_3_7 : run_root_3_3 T5_7 suffix3792 = some suffix3792 := by decide +kernel

private theorem ok_root_3_3_8 : run_root_3_3 T5_8 suffix3792 = some suffix3792 := by decide +kernel

private theorem ok_root_3_3_9 : run_root_3_3 T5_9 suffix3792 = some suffix3792 := by decide +kernel

private theorem ok_root_3_3_10 : run_root_3_3 T5_10 suffix3792 = some suffix3792 := by decide +kernel

private theorem ok_root_3_3_11 : run_root_3_3 T5_11 suffix3792 = some suffix3792 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix3346 = some suffix3792 := by
  have h12 : allH [] run_root_3_3 suffix3792 = some suffix3792 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_11.v).add T3_3.v).add T4_4.v).add v.v) T1_7 T2_11 T3_3 T4_4 v

private theorem ok_root_3_4_0 : run_root_3_4 T5_0 suffix3792 = some suffix3792 := by decide +kernel

private theorem ok_root_3_4_1 : run_root_3_4 T5_1 suffix3792 = some suffix3792 := by decide +kernel

private theorem ok_root_3_4_2 : run_root_3_4 T5_2 suffix3792 = some suffix4000 := by decide +kernel

private theorem ok_root_3_4_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_11.l T3_3.l T4_4.l T5_3.l suffix4001 = some suffix4002 := by decide +kernel

private theorem ok_root_3_4_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_11.l T3_3.l T4_4.l T5_3.r suffix4002 = some suffix4003 := by decide +kernel

private theorem ok_root_3_4_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_11.l T3_3.l T4_4.r T5_3.l suffix4003 = some suffix4004 := by decide +kernel

private theorem ok_root_3_4_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_11.l T3_3.l T4_4.r T5_3.r suffix4004 = some suffix4005 := by decide +kernel

private theorem ok_root_3_4_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_11.l T3_3.r T4_4.l T5_3.l suffix4005 = some suffix4005 := by decide +kernel

private theorem ok_root_3_4_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_11.l T3_3.r T4_4.l T5_3.r suffix4005 = some suffix4005 := by decide +kernel

private theorem ok_root_3_4_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_11.l T3_3.r T4_4.r T5_3.l suffix4005 = some suffix4005 := by decide +kernel

private theorem ok_root_3_4_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_11.l T3_3.r T4_4.r T5_3.r suffix4005 = some suffix4005 := by decide +kernel

private theorem ok_root_3_4_3_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.l T3_3.l.l T4_4.l.l T5_3.l.l suffix4006 = some suffix4038 := by decide +kernel

private theorem ok_root_3_4_3_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.l T3_3.l.l T4_4.l.l T5_3.l.r suffix4038 = some suffix4039 := by decide +kernel

private theorem ok_root_3_4_3_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.l T3_3.l.l T4_4.l.r T5_3.l.l suffix4039 = some suffix4040 := by decide +kernel

private theorem ok_root_3_4_3_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.l T3_3.l.l T4_4.l.r T5_3.l.r suffix4040 = some suffix4041 := by decide +kernel

private theorem ok_root_3_4_3_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.l T3_3.l.r T4_4.l.l T5_3.l.l suffix4041 = some suffix4042 := by decide +kernel

private theorem ok_root_3_4_3_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.l T3_3.l.r T4_4.l.l T5_3.l.r suffix4042 = some suffix4043 := by decide +kernel

private theorem ok_root_3_4_3_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.l T3_3.l.r T4_4.l.r T5_3.l.l suffix4043 = some suffix4044 := by decide +kernel

private theorem ok_root_3_4_3_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.l T3_3.l.r T4_4.l.r T5_3.l.r suffix4044 = some suffix4045 := by decide +kernel

private theorem ok_root_3_4_3_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.r T3_3.l.l T4_4.l.l T5_3.l.l suffix4045 = some suffix4078 := by decide +kernel

private theorem ok_root_3_4_3_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.r T3_3.l.l T4_4.l.l T5_3.l.r suffix4078 = some suffix4111 := by decide +kernel

private theorem ok_root_3_4_3_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.r T3_3.l.l T4_4.l.r T5_3.l.l suffix4111 = some suffix4144 := by decide +kernel

private theorem ok_root_3_4_3_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.r T3_3.l.l T4_4.l.r T5_3.l.r suffix4144 = some suffix4177 := by decide +kernel

private theorem ok_root_3_4_3_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.r T3_3.l.r T4_4.l.l T5_3.l.l suffix4177 = some suffix4210 := by decide +kernel

private theorem ok_root_3_4_3_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.r T3_3.l.r T4_4.l.l T5_3.l.r suffix4210 = some suffix4241 := by decide +kernel

private theorem ok_root_3_4_3_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_11.r.r T3_3.l.r T4_4.l.r T5_3.l.l suffix4241 = some suffix4274 := by decide +kernel

private theorem ok_root_3_4_3_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_11.r.r T3_3.l.r T4_4.l.r T5_3.l.r suffix4274 = some suffix4307 := by decide +kernel

private theorem ok_root_3_4_3_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.l T3_3.l.l T4_4.l.l T5_3.l.l suffix4307 = some suffix4308 := by decide +kernel

private theorem ok_root_3_4_3_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.l T3_3.l.l T4_4.l.l T5_3.l.r suffix4308 = some suffix4309 := by decide +kernel

private theorem ok_root_3_4_3_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.l T3_3.l.l T4_4.l.r T5_3.l.l suffix4309 = some suffix4310 := by decide +kernel

private theorem ok_root_3_4_3_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.l T3_3.l.l T4_4.l.r T5_3.l.r suffix4310 = some suffix4311 := by decide +kernel

private theorem ok_root_3_4_3_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.l T3_3.l.r T4_4.l.l T5_3.l.l suffix4311 = some suffix4312 := by decide +kernel

private theorem ok_root_3_4_3_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.l T3_3.l.r T4_4.l.l T5_3.l.r suffix4312 = some suffix4312 := by decide +kernel

private theorem ok_root_3_4_3_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.l T3_3.l.r T4_4.l.r T5_3.l.l suffix4312 = some suffix4313 := by decide +kernel

private theorem ok_root_3_4_3_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.l T3_3.l.r T4_4.l.r T5_3.l.r suffix4313 = some suffix4314 := by decide +kernel

private theorem ok_root_3_4_3_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.r T3_3.l.l T4_4.l.l T5_3.l.l suffix4314 = some suffix4347 := by decide +kernel

private theorem ok_root_3_4_3_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.r T3_3.l.l T4_4.l.l T5_3.l.r suffix4347 = some suffix4348 := by decide +kernel

private theorem ok_root_3_4_3_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.r T3_3.l.l T4_4.l.r T5_3.l.l suffix4348 = some suffix4349 := by decide +kernel

private theorem ok_root_3_4_3_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.r T3_3.l.l T4_4.l.r T5_3.l.r suffix4349 = some suffix4350 := by decide +kernel

private theorem ok_root_3_4_3_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.r T3_3.l.r T4_4.l.l T5_3.l.l suffix4350 = some suffix4351 := by decide +kernel

private theorem ok_root_3_4_3_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.r T3_3.l.r T4_4.l.l T5_3.l.r suffix4351 = some suffix4352 := by decide +kernel

private theorem ok_root_3_4_3_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_11.r.r T3_3.l.r T4_4.l.r T5_3.l.l suffix4352 = some suffix4353 := by decide +kernel

private theorem ok_root_3_4_3_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_11.r.r T3_3.l.r T4_4.l.r T5_3.l.r suffix4353 = some suffix4354 := by decide +kernel

private theorem ok_root_3_4_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_11.r T3_3.l T4_4.l T5_3.l suffix4005 = some suffix4354 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_11.r T3_3.l T4_4.l T5_3.l suffix4006 = some suffix4354
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4307)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
            · exact ok_root_3_4_3_b8_b0
            · exact ok_root_3_4_3_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4040)
            · exact ok_root_3_4_3_b8_b2
            · exact ok_root_3_4_3_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4042)
            · exact ok_root_3_4_3_b8_b4
            · exact ok_root_3_4_3_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
            · exact ok_root_3_4_3_b8_b6
            · exact ok_root_3_4_3_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4177)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
            · exact ok_root_3_4_3_b8_b8
            · exact ok_root_3_4_3_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4144)
            · exact ok_root_3_4_3_b8_b10
            · exact ok_root_3_4_3_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4210)
            · exact ok_root_3_4_3_b8_b12
            · exact ok_root_3_4_3_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4274)
            · exact ok_root_3_4_3_b8_b14
            · exact ok_root_3_4_3_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4314)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4311)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4308)
            · exact ok_root_3_4_3_b8_b16
            · exact ok_root_3_4_3_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4310)
            · exact ok_root_3_4_3_b8_b18
            · exact ok_root_3_4_3_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4312)
            · exact ok_root_3_4_3_b8_b20
            · exact ok_root_3_4_3_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4313)
            · exact ok_root_3_4_3_b8_b22
            · exact ok_root_3_4_3_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4347)
            · exact ok_root_3_4_3_b8_b24
            · exact ok_root_3_4_3_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
            · exact ok_root_3_4_3_b8_b26
            · exact ok_root_3_4_3_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4351)
            · exact ok_root_3_4_3_b8_b28
            · exact ok_root_3_4_3_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4353)
            · exact ok_root_3_4_3_b8_b30
            · exact ok_root_3_4_3_b8_b31

private theorem ok_root_3_4_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_11.r T3_3.l T4_4.l T5_3.r suffix4354 = some suffix4370 := by decide +kernel

private theorem ok_root_3_4_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_11.r T3_3.l T4_4.r T5_3.l suffix4370 = some suffix4493 := by decide +kernel

private theorem ok_root_3_4_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_11.r T3_3.l T4_4.r T5_3.r suffix4493 = some suffix4536 := by decide +kernel

private theorem ok_root_3_4_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_11.r T3_3.r T4_4.l T5_3.l suffix4536 = some suffix4549 := by decide +kernel

private theorem ok_root_3_4_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_11.r T3_3.r T4_4.l T5_3.r suffix4549 = some suffix4553 := by decide +kernel

private theorem ok_root_3_4_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_11.r T3_3.r T4_4.r T5_3.l suffix4553 = some suffix4562 := by decide +kernel

private theorem ok_root_3_4_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_11.r T3_3.r T4_4.r T5_3.r suffix4562 = some suffix4569 := by decide +kernel

private theorem ok_root_3_4_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_11.l T3_3.l T4_4.l T5_3.l suffix4569 = some suffix4569 := by decide +kernel

private theorem ok_root_3_4_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_11.l T3_3.l T4_4.l T5_3.r suffix4569 = some suffix4569 := by decide +kernel

private theorem ok_root_3_4_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_11.l T3_3.l T4_4.r T5_3.l suffix4569 = some suffix4569 := by decide +kernel

private theorem ok_root_3_4_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_11.l T3_3.l T4_4.r T5_3.r suffix4569 = some suffix4569 := by decide +kernel

private theorem ok_root_3_4_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_11.l T3_3.r T4_4.l T5_3.l suffix4569 = some suffix4569 := by decide +kernel

private theorem ok_root_3_4_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_11.l T3_3.r T4_4.l T5_3.r suffix4569 = some suffix4569 := by decide +kernel

private theorem ok_root_3_4_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_11.l T3_3.r T4_4.r T5_3.l suffix4569 = some suffix4569 := by decide +kernel

private theorem ok_root_3_4_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_11.l T3_3.r T4_4.r T5_3.r suffix4569 = some suffix4569 := by decide +kernel

private theorem ok_root_3_4_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_11.r T3_3.l T4_4.l T5_3.l suffix4569 = some suffix4578 := by decide +kernel

private theorem ok_root_3_4_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_11.r T3_3.l T4_4.l T5_3.r suffix4578 = some suffix4579 := by decide +kernel

private theorem ok_root_3_4_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_11.r T3_3.l T4_4.r T5_3.l suffix4579 = some suffix4580 := by decide +kernel

private theorem ok_root_3_4_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_11.r T3_3.l T4_4.r T5_3.r suffix4580 = some suffix4581 := by decide +kernel

private theorem ok_root_3_4_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_11.r T3_3.r T4_4.l T5_3.l suffix4581 = some suffix4582 := by decide +kernel

private theorem ok_root_3_4_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_11.r T3_3.r T4_4.l T5_3.r suffix4582 = some suffix4582 := by decide +kernel

private theorem ok_root_3_4_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_11.r T3_3.r T4_4.r T5_3.l suffix4582 = some suffix4583 := by decide +kernel

private theorem ok_root_3_4_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_11.r T3_3.r T4_4.r T5_3.r suffix4583 = some suffix4584 := by decide +kernel

private theorem ok_root_3_4_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_11.v).add T3_3.v).add T4_4.v).add T5_3.v) T1_7 T2_11 T3_3 T4_4 T5_3 suffix4000 = some suffix4584 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_11 T3_3 T4_4 T5_3 suffix4001 = some suffix4584
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4005)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4005)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4002)
            · exact ok_root_3_4_3_b0
            · exact ok_root_3_4_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4004)
            · exact ok_root_3_4_3_b2
            · exact ok_root_3_4_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4005)
            · exact ok_root_3_4_3_b4
            · exact ok_root_3_4_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4005)
            · exact ok_root_3_4_3_b6
            · exact ok_root_3_4_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4536)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4354)
            · exact ok_root_3_4_3_b8
            · exact ok_root_3_4_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4493)
            · exact ok_root_3_4_3_b10
            · exact ok_root_3_4_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4549)
            · exact ok_root_3_4_3_b12
            · exact ok_root_3_4_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4562)
            · exact ok_root_3_4_3_b14
            · exact ok_root_3_4_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
            · exact ok_root_3_4_3_b16
            · exact ok_root_3_4_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
            · exact ok_root_3_4_3_b18
            · exact ok_root_3_4_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
            · exact ok_root_3_4_3_b20
            · exact ok_root_3_4_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
            · exact ok_root_3_4_3_b22
            · exact ok_root_3_4_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
            · exact ok_root_3_4_3_b24
            · exact ok_root_3_4_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
            · exact ok_root_3_4_3_b26
            · exact ok_root_3_4_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4582)
            · exact ok_root_3_4_3_b28
            · exact ok_root_3_4_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4583)
            · exact ok_root_3_4_3_b30
            · exact ok_root_3_4_3_b31

private theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix4584 = some suffix4588 := by decide +kernel

private theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix4588 = some suffix4588 := by decide +kernel

private theorem ok_root_3_4_6 : run_root_3_4 T5_6 suffix4588 = some suffix4588 := by decide +kernel

private theorem ok_root_3_4_7 : run_root_3_4 T5_7 suffix4588 = some suffix4588 := by decide +kernel

private theorem ok_root_3_4_8 : run_root_3_4 T5_8 suffix4588 = some suffix4588 := by decide +kernel

private theorem ok_root_3_4_9 : run_root_3_4 T5_9 suffix4588 = some suffix4588 := by decide +kernel

private theorem ok_root_3_4_10 : run_root_3_4 T5_10 suffix4588 = some suffix4588 := by decide +kernel

private theorem ok_root_3_4_11 : run_root_3_4 T5_11 suffix4588 = some suffix4588 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix3792 = some suffix4588 := by
  have h12 : allH [] run_root_3_4 suffix4588 = some suffix4588 := rfl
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

private theorem ok_root_3_5 : run_root_3 T4_5 suffix4588 = some suffix4596 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix4596 = some suffix4596 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix4596 = some suffix4596 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix4596 = some suffix4596 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix4596 = some suffix4596 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix4596 = some suffix4596 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix4596 = some suffix4596 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix3344 = some suffix4596 := by
  have h12 : allH [] run_root_3 suffix4596 = some suffix4596 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix4596 = some suffix4607 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix4607 = some suffix4612 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4612 = some suffix4636 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4636 = some suffix4807 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4807 = some suffix4854 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4854 = some suffix4883 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4883 = some suffix4984 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4984 = some suffix5003 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_11.v) T1_7 T2_11 L3 L4 L5 suffix0 = some suffix5003 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_11

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_7_11 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_11 L3 L4 L5 hs_7_11 = true := by
  rw [Replay07_11.original]
  exact Replay07_11.checked
#print axioms sub2_7_11
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_7_11 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
