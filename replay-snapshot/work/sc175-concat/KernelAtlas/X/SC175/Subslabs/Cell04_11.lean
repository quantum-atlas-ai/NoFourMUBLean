import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell04_11
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_11.v).add v.v) T1_4 T2_11 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix11 = some suffix17 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix17 = some suffix22 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix22 = some suffix34 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix34 = some suffix59 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix59 = some suffix73 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix73 = some suffix79 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix79 = some suffix292 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_11.v).add T3_8.v).add v.v) T1_4 T2_11 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix292 = some suffix292 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix292 = some suffix292 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix292 = some suffix294 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix294 = some suffix294 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix294 = some suffix294 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix294 = some suffix296 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix296 = some suffix382 := by decide +kernel

private noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_8.v).add T4_7.v).add v.v) T1_4 T2_11 T3_8 T4_7 v

private theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix382 = some suffix382 := by decide +kernel

private theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix382 = some suffix382 := by decide +kernel

private theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix382 = some suffix382 := by decide +kernel

private theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix382 = some suffix382 := by decide +kernel

private theorem ok_root_8_7_4 : run_root_8_7 T5_4 suffix382 = some suffix382 := by decide +kernel

private theorem ok_root_8_7_5 : run_root_8_7 T5_5 suffix382 = some suffix382 := by decide +kernel

private theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix382 = some suffix382 := by decide +kernel

private theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix382 = some suffix395 := by decide +kernel

private theorem ok_root_8_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.l T4_7.l T5_8.l suffix396 = some suffix397 := by decide +kernel

private theorem ok_root_8_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.l T4_7.l T5_8.r suffix397 = some suffix457 := by decide +kernel

private theorem ok_root_8_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.l T4_7.r T5_8.l suffix457 = some suffix458 := by decide +kernel

private theorem ok_root_8_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.l T4_7.r T5_8.r suffix458 = some suffix651 := by decide +kernel

private theorem ok_root_8_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.r T4_7.l T5_8.l suffix651 = some suffix652 := by decide +kernel

private theorem ok_root_8_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.r T4_7.l T5_8.r suffix652 = some suffix668 := by decide +kernel

private theorem ok_root_8_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.r T4_7.r T5_8.l suffix668 = some suffix669 := by decide +kernel

private theorem ok_root_8_7_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.r T4_7.r T5_8.r suffix669 = some suffix826 := by decide +kernel

private theorem ok_root_8_7_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.l T4_7.l T5_8.l suffix826 = some suffix827 := by decide +kernel

private theorem ok_root_8_7_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.l T4_7.l T5_8.r suffix827 = some suffix844 := by decide +kernel

private theorem ok_root_8_7_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.l T4_7.r T5_8.l suffix844 = some suffix845 := by decide +kernel

private theorem ok_root_8_7_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.l T4_7.r T5_8.r suffix845 = some suffix862 := by decide +kernel

private theorem ok_root_8_7_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.r T4_7.l T5_8.l suffix862 = some suffix863 := by decide +kernel

private theorem ok_root_8_7_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.r T4_7.l T5_8.r suffix863 = some suffix882 := by decide +kernel

private theorem ok_root_8_7_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.r T4_7.r T5_8.l suffix882 = some suffix883 := by decide +kernel

private theorem ok_root_8_7_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.r T4_7.r T5_8.r suffix883 = some suffix979 := by decide +kernel

private theorem ok_root_8_7_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.l T4_7.l T5_8.l suffix979 = some suffix1012 := by decide +kernel

private theorem ok_root_8_7_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.l.l T5_8.r.l suffix1013 = some suffix1037 := by decide +kernel

private theorem ok_root_8_7_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.l.l T5_8.r.r suffix1037 = some suffix1038 := by decide +kernel

private theorem ok_root_8_7_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.l.r T5_8.r.l suffix1038 = some suffix1071 := by decide +kernel

private theorem ok_root_8_7_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.l.r T5_8.r.r suffix1071 = some suffix1103 := by decide +kernel

private theorem ok_root_8_7_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.l.l T5_8.r.l suffix1103 = some suffix1104 := by decide +kernel

private theorem ok_root_8_7_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.l.l T5_8.r.r suffix1104 = some suffix1105 := by decide +kernel

private theorem ok_root_8_7_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.l.r T5_8.r.l suffix1105 = some suffix1135 := by decide +kernel

private theorem ok_root_8_7_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.l.r T5_8.r.r suffix1135 = some suffix1161 := by decide +kernel

private theorem ok_root_8_7_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.l.l T5_8.r.l suffix1161 = some suffix1194 := by decide +kernel

private theorem ok_root_8_7_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.l.l T5_8.r.r suffix1194 = some suffix1195 := by decide +kernel

private theorem ok_root_8_7_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.l.r T5_8.r.l suffix1195 = some suffix1228 := by decide +kernel

private theorem ok_root_8_7_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.l.r T5_8.r.r suffix1228 = some suffix1261 := by decide +kernel

private theorem ok_root_8_7_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.l.l T5_8.r.l suffix1261 = some suffix1291 := by decide +kernel

private theorem ok_root_8_7_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.l.l T5_8.r.r suffix1291 = some suffix1292 := by decide +kernel

private theorem ok_root_8_7_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.l.r T5_8.r.l suffix1292 = some suffix1325 := by decide +kernel

private theorem ok_root_8_7_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.l.r T5_8.r.r suffix1325 = some suffix1358 := by decide +kernel

private theorem ok_root_8_7_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.l.l T5_8.r.l suffix1358 = some suffix1359 := by decide +kernel

private theorem ok_root_8_7_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.l.l T5_8.r.r suffix1359 = some suffix1360 := by decide +kernel

private theorem ok_root_8_7_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.l.r T5_8.r.l suffix1360 = some suffix1361 := by decide +kernel

private theorem ok_root_8_7_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.l.r T5_8.r.r suffix1361 = some suffix1375 := by decide +kernel

private theorem ok_root_8_7_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.l.l T5_8.r.l suffix1375 = some suffix1376 := by decide +kernel

private theorem ok_root_8_7_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.l.l T5_8.r.r suffix1376 = some suffix1377 := by decide +kernel

private theorem ok_root_8_7_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.l.r T5_8.r.l suffix1377 = some suffix1378 := by decide +kernel

private theorem ok_root_8_7_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.l.r T5_8.r.r suffix1378 = some suffix1392 := by decide +kernel

private theorem ok_root_8_7_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.l.l T5_8.r.l suffix1392 = some suffix1424 := by decide +kernel

private theorem ok_root_8_7_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.l.l T5_8.r.r suffix1424 = some suffix1438 := by decide +kernel

private theorem ok_root_8_7_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.l.r T5_8.r.l suffix1438 = some suffix1471 := by decide +kernel

private theorem ok_root_8_7_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.l.r T5_8.r.r suffix1471 = some suffix1503 := by decide +kernel

private theorem ok_root_8_7_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.l.l T5_8.r.l suffix1503 = some suffix1529 := by decide +kernel

private theorem ok_root_8_7_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.l.l T5_8.r.r suffix1529 = some suffix1543 := by decide +kernel

private theorem ok_root_8_7_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.l.r T5_8.r.l suffix1543 = some suffix1576 := by decide +kernel

private theorem ok_root_8_7_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.l.r T5_8.r.r suffix1576 = some suffix1609 := by decide +kernel

private theorem ok_root_8_7_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.l T4_7.l T5_8.r suffix1012 = some suffix1609 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.l T3_8.l T4_7.l T5_8.r suffix1013 = some suffix1609
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1358)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1037)
            · exact ok_root_8_7_8_b17_b0
            · exact ok_root_8_7_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_8_7_8_b17_b2
            · exact ok_root_8_7_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
            · exact ok_root_8_7_8_b17_b4
            · exact ok_root_8_7_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
            · exact ok_root_8_7_8_b17_b6
            · exact ok_root_8_7_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1261)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
            · exact ok_root_8_7_8_b17_b8
            · exact ok_root_8_7_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1228)
            · exact ok_root_8_7_8_b17_b10
            · exact ok_root_8_7_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_8_7_8_b17_b12
            · exact ok_root_8_7_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
            · exact ok_root_8_7_8_b17_b14
            · exact ok_root_8_7_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1392)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
            · exact ok_root_8_7_8_b17_b16
            · exact ok_root_8_7_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1361)
            · exact ok_root_8_7_8_b17_b18
            · exact ok_root_8_7_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
            · exact ok_root_8_7_8_b17_b20
            · exact ok_root_8_7_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
            · exact ok_root_8_7_8_b17_b22
            · exact ok_root_8_7_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_8_7_8_b17_b24
            · exact ok_root_8_7_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1471)
            · exact ok_root_8_7_8_b17_b26
            · exact ok_root_8_7_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1529)
            · exact ok_root_8_7_8_b17_b28
            · exact ok_root_8_7_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1576)
            · exact ok_root_8_7_8_b17_b30
            · exact ok_root_8_7_8_b17_b31

private theorem ok_root_8_7_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.l T4_7.r T5_8.l suffix1609 = some suffix1626 := by decide +kernel

private theorem ok_root_8_7_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.l T5_8.r.l suffix1627 = some suffix1645 := by decide +kernel

private theorem ok_root_8_7_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.l T5_8.r.r suffix1645 = some suffix1673 := by decide +kernel

private theorem ok_root_8_7_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.r T5_8.r.l suffix1673 = some suffix1674 := by decide +kernel

private theorem ok_root_8_7_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.r T5_8.r.r suffix1674 = some suffix1680 := by decide +kernel

private theorem ok_root_8_7_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.l T5_8.r.l suffix1680 = some suffix1681 := by decide +kernel

private theorem ok_root_8_7_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.l T5_8.r.r suffix1681 = some suffix1714 := by decide +kernel

private theorem ok_root_8_7_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.r T5_8.r.l suffix1714 = some suffix1715 := by decide +kernel

private theorem ok_root_8_7_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.r T5_8.r.r suffix1715 = some suffix1735 := by decide +kernel

private theorem ok_root_8_7_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.l T5_8.r.l suffix1735 = some suffix1765 := by decide +kernel

private theorem ok_root_8_7_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.l T5_8.r.r suffix1765 = some suffix1798 := by decide +kernel

private theorem ok_root_8_7_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.r T5_8.r.l suffix1798 = some suffix1799 := by decide +kernel

private theorem ok_root_8_7_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.r T5_8.r.r suffix1799 = some suffix1821 := by decide +kernel

private theorem ok_root_8_7_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.l T5_8.r.l suffix1821 = some suffix1854 := by decide +kernel

private theorem ok_root_8_7_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.l T5_8.r.r suffix1854 = some suffix1887 := by decide +kernel

private theorem ok_root_8_7_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.r T5_8.r.l suffix1887 = some suffix1888 := by decide +kernel

private theorem ok_root_8_7_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.r T5_8.r.r suffix1888 = some suffix1921 := by decide +kernel

private theorem ok_root_8_7_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.l T5_8.r.l suffix1921 = some suffix1922 := by decide +kernel

private theorem ok_root_8_7_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.l T5_8.r.r suffix1922 = some suffix1932 := by decide +kernel

private theorem ok_root_8_7_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.r T5_8.r.l suffix1932 = some suffix1933 := by decide +kernel

private theorem ok_root_8_7_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.r T5_8.r.r suffix1933 = some suffix1934 := by decide +kernel

private theorem ok_root_8_7_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.l T5_8.r.l suffix1934 = some suffix1935 := by decide +kernel

private theorem ok_root_8_7_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.l T5_8.r.r suffix1935 = some suffix1960 := by decide +kernel

private theorem ok_root_8_7_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.r T5_8.r.l suffix1960 = some suffix1961 := by decide +kernel

private theorem ok_root_8_7_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.r T5_8.r.r suffix1961 = some suffix1973 := by decide +kernel

private theorem ok_root_8_7_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.l T5_8.r.l suffix1973 = some suffix1999 := by decide +kernel

private theorem ok_root_8_7_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.l T5_8.r.r suffix1999 = some suffix2030 := by decide +kernel

private theorem ok_root_8_7_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.r T5_8.r.l suffix2030 = some suffix2031 := by decide +kernel

private theorem ok_root_8_7_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.r T5_8.r.r suffix2031 = some suffix2042 := by decide +kernel

private theorem ok_root_8_7_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.l T5_8.r.l suffix2042 = some suffix2075 := by decide +kernel

private theorem ok_root_8_7_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.l T5_8.r.r suffix2075 = some suffix2108 := by decide +kernel

private theorem ok_root_8_7_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.r T5_8.r.l suffix2108 = some suffix2109 := by decide +kernel

private theorem ok_root_8_7_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.r T5_8.r.r suffix2109 = some suffix2142 := by decide +kernel

private theorem ok_root_8_7_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.l T4_7.r T5_8.r suffix1626 = some suffix2142 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.l T3_8.l T4_7.r T5_8.r suffix1627 = some suffix2142
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1921)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1645)
            · exact ok_root_8_7_8_b19_b0
            · exact ok_root_8_7_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1674)
            · exact ok_root_8_7_8_b19_b2
            · exact ok_root_8_7_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
            · exact ok_root_8_7_8_b19_b4
            · exact ok_root_8_7_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1715)
            · exact ok_root_8_7_8_b19_b6
            · exact ok_root_8_7_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
            · exact ok_root_8_7_8_b19_b8
            · exact ok_root_8_7_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
            · exact ok_root_8_7_8_b19_b10
            · exact ok_root_8_7_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
            · exact ok_root_8_7_8_b19_b12
            · exact ok_root_8_7_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1888)
            · exact ok_root_8_7_8_b19_b14
            · exact ok_root_8_7_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1973)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
            · exact ok_root_8_7_8_b19_b16
            · exact ok_root_8_7_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
            · exact ok_root_8_7_8_b19_b18
            · exact ok_root_8_7_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
            · exact ok_root_8_7_8_b19_b20
            · exact ok_root_8_7_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_8_7_8_b19_b22
            · exact ok_root_8_7_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1999)
            · exact ok_root_8_7_8_b19_b24
            · exact ok_root_8_7_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
            · exact ok_root_8_7_8_b19_b26
            · exact ok_root_8_7_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2075)
            · exact ok_root_8_7_8_b19_b28
            · exact ok_root_8_7_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
            · exact ok_root_8_7_8_b19_b30
            · exact ok_root_8_7_8_b19_b31

private theorem ok_root_8_7_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.r T4_7.l T5_8.l suffix2142 = some suffix2158 := by decide +kernel

private theorem ok_root_8_7_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.r T4_7.l T5_8.r suffix2158 = some suffix2263 := by decide +kernel

private theorem ok_root_8_7_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.r T4_7.r T5_8.l suffix2263 = some suffix2282 := by decide +kernel

private theorem ok_root_8_7_8_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.l T5_8.r.l suffix2283 = some suffix2284 := by decide +kernel

private theorem ok_root_8_7_8_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.l T5_8.r.r suffix2284 = some suffix2311 := by decide +kernel

private theorem ok_root_8_7_8_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.r T5_8.r.l suffix2311 = some suffix2312 := by decide +kernel

private theorem ok_root_8_7_8_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.r T5_8.r.r suffix2312 = some suffix2338 := by decide +kernel

private theorem ok_root_8_7_8_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.l T5_8.r.l suffix2338 = some suffix2339 := by decide +kernel

private theorem ok_root_8_7_8_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.l T5_8.r.r suffix2339 = some suffix2340 := by decide +kernel

private theorem ok_root_8_7_8_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.r T5_8.r.l suffix2340 = some suffix2341 := by decide +kernel

private theorem ok_root_8_7_8_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.r T5_8.r.r suffix2341 = some suffix2342 := by decide +kernel

private theorem ok_root_8_7_8_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.l T5_8.r.l suffix2342 = some suffix2375 := by decide +kernel

private theorem ok_root_8_7_8_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.l T5_8.r.r suffix2375 = some suffix2408 := by decide +kernel

private theorem ok_root_8_7_8_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.r T5_8.r.l suffix2408 = some suffix2409 := by decide +kernel

private theorem ok_root_8_7_8_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.r T5_8.r.r suffix2409 = some suffix2442 := by decide +kernel

private theorem ok_root_8_7_8_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.l T5_8.r.l suffix2442 = some suffix2443 := by decide +kernel

private theorem ok_root_8_7_8_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.l T5_8.r.r suffix2443 = some suffix2473 := by decide +kernel

private theorem ok_root_8_7_8_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.r T5_8.r.l suffix2473 = some suffix2474 := by decide +kernel

private theorem ok_root_8_7_8_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.r T5_8.r.r suffix2474 = some suffix2507 := by decide +kernel

private theorem ok_root_8_7_8_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.l T5_8.r.l suffix2507 = some suffix2508 := by decide +kernel

private theorem ok_root_8_7_8_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.l T5_8.r.r suffix2508 = some suffix2527 := by decide +kernel

private theorem ok_root_8_7_8_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.r T5_8.r.l suffix2527 = some suffix2528 := by decide +kernel

private theorem ok_root_8_7_8_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.r T5_8.r.r suffix2528 = some suffix2545 := by decide +kernel

private theorem ok_root_8_7_8_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.l T5_8.r.l suffix2545 = some suffix2546 := by decide +kernel

private theorem ok_root_8_7_8_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.l T5_8.r.r suffix2546 = some suffix2547 := by decide +kernel

private theorem ok_root_8_7_8_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.r T5_8.r.l suffix2547 = some suffix2548 := by decide +kernel

private theorem ok_root_8_7_8_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.r T5_8.r.r suffix2548 = some suffix2549 := by decide +kernel

private theorem ok_root_8_7_8_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.l T5_8.r.l suffix2549 = some suffix2582 := by decide +kernel

private theorem ok_root_8_7_8_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.l T5_8.r.r suffix2582 = some suffix2615 := by decide +kernel

private theorem ok_root_8_7_8_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.r T5_8.r.l suffix2615 = some suffix2616 := by decide +kernel

private theorem ok_root_8_7_8_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.r T5_8.r.r suffix2616 = some suffix2649 := by decide +kernel

private theorem ok_root_8_7_8_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.l T5_8.r.l suffix2649 = some suffix2650 := by decide +kernel

private theorem ok_root_8_7_8_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.l T5_8.r.r suffix2650 = some suffix2679 := by decide +kernel

private theorem ok_root_8_7_8_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.r T5_8.r.l suffix2679 = some suffix2680 := by decide +kernel

private theorem ok_root_8_7_8_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.r T5_8.r.r suffix2680 = some suffix2713 := by decide +kernel

private theorem ok_root_8_7_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.r T4_7.r T5_8.r suffix2282 = some suffix2713 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.l T3_8.r T4_7.r T5_8.r suffix2283 = some suffix2713
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2342)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2338)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2284)
            · exact ok_root_8_7_8_b23_b0
            · exact ok_root_8_7_8_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2312)
            · exact ok_root_8_7_8_b23_b2
            · exact ok_root_8_7_8_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
            · exact ok_root_8_7_8_b23_b4
            · exact ok_root_8_7_8_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
            · exact ok_root_8_7_8_b23_b6
            · exact ok_root_8_7_8_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2442)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
            · exact ok_root_8_7_8_b23_b8
            · exact ok_root_8_7_8_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2409)
            · exact ok_root_8_7_8_b23_b10
            · exact ok_root_8_7_8_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2443)
            · exact ok_root_8_7_8_b23_b12
            · exact ok_root_8_7_8_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_8_7_8_b23_b14
            · exact ok_root_8_7_8_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2549)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2545)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
            · exact ok_root_8_7_8_b23_b16
            · exact ok_root_8_7_8_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2528)
            · exact ok_root_8_7_8_b23_b18
            · exact ok_root_8_7_8_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2546)
            · exact ok_root_8_7_8_b23_b20
            · exact ok_root_8_7_8_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2548)
            · exact ok_root_8_7_8_b23_b22
            · exact ok_root_8_7_8_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2582)
            · exact ok_root_8_7_8_b23_b24
            · exact ok_root_8_7_8_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2616)
            · exact ok_root_8_7_8_b23_b26
            · exact ok_root_8_7_8_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2650)
            · exact ok_root_8_7_8_b23_b28
            · exact ok_root_8_7_8_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2680)
            · exact ok_root_8_7_8_b23_b30
            · exact ok_root_8_7_8_b23_b31

private theorem ok_root_8_7_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_8.l T4_7.l T5_8.l suffix2713 = some suffix2849 := by decide +kernel

private theorem ok_root_8_7_8_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.l.l T4_7.l.l T5_8.r.l suffix2850 = some suffix2868 := by decide +kernel

private theorem ok_root_8_7_8_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.l.l T4_7.l.l T5_8.r.r suffix2868 = some suffix2869 := by decide +kernel

private theorem ok_root_8_7_8_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.l.l T4_7.l.r T5_8.r.l suffix2869 = some suffix2899 := by decide +kernel

private theorem ok_root_8_7_8_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.l.l T4_7.l.r T5_8.r.r suffix2899 = some suffix2925 := by decide +kernel

private theorem ok_root_8_7_8_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.l.r T4_7.l.l T5_8.r.l suffix2925 = some suffix2926 := by decide +kernel

private theorem ok_root_8_7_8_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.l.r T4_7.l.l T5_8.r.r suffix2926 = some suffix2927 := by decide +kernel

private theorem ok_root_8_7_8_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.l.r T4_7.l.r T5_8.r.l suffix2927 = some suffix2960 := by decide +kernel

private theorem ok_root_8_7_8_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.l.r T4_7.l.r T5_8.r.r suffix2960 = some suffix2993 := by decide +kernel

private theorem ok_root_8_7_8_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.l.l T4_7.l.l T5_8.r.l suffix2993 = some suffix2994 := by decide +kernel

private theorem ok_root_8_7_8_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.l.l T4_7.l.l T5_8.r.r suffix2994 = some suffix2995 := by decide +kernel

private theorem ok_root_8_7_8_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.l.l T4_7.l.r T5_8.r.l suffix2995 = some suffix2996 := by decide +kernel

private theorem ok_root_8_7_8_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.l.l T4_7.l.r T5_8.r.r suffix2996 = some suffix2997 := by decide +kernel

private theorem ok_root_8_7_8_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.l.r T4_7.l.l T5_8.r.l suffix2997 = some suffix2998 := by decide +kernel

private theorem ok_root_8_7_8_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.l.r T4_7.l.l T5_8.r.r suffix2998 = some suffix2999 := by decide +kernel

private theorem ok_root_8_7_8_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.l.r T4_7.l.r T5_8.r.l suffix2999 = some suffix3000 := by decide +kernel

private theorem ok_root_8_7_8_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.l.r T4_7.l.r T5_8.r.r suffix3000 = some suffix3001 := by decide +kernel

private theorem ok_root_8_7_8_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.l.l T4_7.l.l T5_8.r.l suffix3001 = some suffix3029 := by decide +kernel

private theorem ok_root_8_7_8_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.l.l T4_7.l.l T5_8.r.r suffix3029 = some suffix3030 := by decide +kernel

private theorem ok_root_8_7_8_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.l.l T4_7.l.r T5_8.r.l suffix3030 = some suffix3063 := by decide +kernel

private theorem ok_root_8_7_8_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.l.l T4_7.l.r T5_8.r.r suffix3063 = some suffix3094 := by decide +kernel

private theorem ok_root_8_7_8_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.l.r T4_7.l.l T5_8.r.l suffix3094 = some suffix3127 := by decide +kernel

private theorem ok_root_8_7_8_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.l.r T4_7.l.l T5_8.r.r suffix3127 = some suffix3152 := by decide +kernel

private theorem ok_root_8_7_8_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.l.r T4_7.l.r T5_8.r.l suffix3152 = some suffix3185 := by decide +kernel

private theorem ok_root_8_7_8_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.l.r T4_7.l.r T5_8.r.r suffix3185 = some suffix3218 := by decide +kernel

private theorem ok_root_8_7_8_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.l.l T4_7.l.l T5_8.r.l suffix3218 = some suffix3219 := by decide +kernel

private theorem ok_root_8_7_8_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.l.l T4_7.l.l T5_8.r.r suffix3219 = some suffix3220 := by decide +kernel

private theorem ok_root_8_7_8_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.l.l T4_7.l.r T5_8.r.l suffix3220 = some suffix3221 := by decide +kernel

private theorem ok_root_8_7_8_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.l.l T4_7.l.r T5_8.r.r suffix3221 = some suffix3222 := by decide +kernel

private theorem ok_root_8_7_8_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.l.r T4_7.l.l T5_8.r.l suffix3222 = some suffix3242 := by decide +kernel

private theorem ok_root_8_7_8_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.l.r T4_7.l.l T5_8.r.r suffix3242 = some suffix3243 := by decide +kernel

private theorem ok_root_8_7_8_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.l.r T4_7.l.r T5_8.r.l suffix3243 = some suffix3276 := by decide +kernel

private theorem ok_root_8_7_8_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.l.r T4_7.l.r T5_8.r.r suffix3276 = some suffix3309 := by decide +kernel

private theorem ok_root_8_7_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_8.l T4_7.l T5_8.r suffix2849 = some suffix3309 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_8.l T4_7.l T5_8.r suffix2850 = some suffix3309
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3001)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2993)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2868)
            · exact ok_root_8_7_8_b25_b0
            · exact ok_root_8_7_8_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
            · exact ok_root_8_7_8_b25_b2
            · exact ok_root_8_7_8_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2926)
            · exact ok_root_8_7_8_b25_b4
            · exact ok_root_8_7_8_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2960)
            · exact ok_root_8_7_8_b25_b6
            · exact ok_root_8_7_8_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2994)
            · exact ok_root_8_7_8_b25_b8
            · exact ok_root_8_7_8_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
            · exact ok_root_8_7_8_b25_b10
            · exact ok_root_8_7_8_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
            · exact ok_root_8_7_8_b25_b12
            · exact ok_root_8_7_8_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3000)
            · exact ok_root_8_7_8_b25_b14
            · exact ok_root_8_7_8_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3218)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
            · exact ok_root_8_7_8_b25_b16
            · exact ok_root_8_7_8_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3063)
            · exact ok_root_8_7_8_b25_b18
            · exact ok_root_8_7_8_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
            · exact ok_root_8_7_8_b25_b20
            · exact ok_root_8_7_8_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3185)
            · exact ok_root_8_7_8_b25_b22
            · exact ok_root_8_7_8_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3219)
            · exact ok_root_8_7_8_b25_b24
            · exact ok_root_8_7_8_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3221)
            · exact ok_root_8_7_8_b25_b26
            · exact ok_root_8_7_8_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3242)
            · exact ok_root_8_7_8_b25_b28
            · exact ok_root_8_7_8_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3276)
            · exact ok_root_8_7_8_b25_b30
            · exact ok_root_8_7_8_b25_b31

private theorem ok_root_8_7_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_8.l T4_7.r T5_8.l suffix3309 = some suffix3326 := by decide +kernel

private theorem ok_root_8_7_8_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.l suffix3327 = some suffix3349 := by decide +kernel

private theorem ok_root_8_7_8_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.r suffix3349 = some suffix3376 := by decide +kernel

private theorem ok_root_8_7_8_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.l suffix3376 = some suffix3377 := by decide +kernel

private theorem ok_root_8_7_8_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.r suffix3377 = some suffix3390 := by decide +kernel

private theorem ok_root_8_7_8_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.l suffix3390 = some suffix3423 := by decide +kernel

private theorem ok_root_8_7_8_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.r suffix3423 = some suffix3456 := by decide +kernel

private theorem ok_root_8_7_8_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.l suffix3456 = some suffix3457 := by decide +kernel

private theorem ok_root_8_7_8_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.r suffix3457 = some suffix3490 := by decide +kernel

private theorem ok_root_8_7_8_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.l suffix3490 = some suffix3491 := by decide +kernel

private theorem ok_root_8_7_8_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.r suffix3491 = some suffix3492 := by decide +kernel

private theorem ok_root_8_7_8_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.l suffix3492 = some suffix3493 := by decide +kernel

private theorem ok_root_8_7_8_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.r suffix3493 = some suffix3494 := by decide +kernel

private theorem ok_root_8_7_8_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.l suffix3494 = some suffix3495 := by decide +kernel

private theorem ok_root_8_7_8_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.r suffix3495 = some suffix3525 := by decide +kernel

private theorem ok_root_8_7_8_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.l suffix3525 = some suffix3526 := by decide +kernel

private theorem ok_root_8_7_8_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.r suffix3526 = some suffix3552 := by decide +kernel

private theorem ok_root_8_7_8_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.l suffix3552 = some suffix3579 := by decide +kernel

private theorem ok_root_8_7_8_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.r suffix3579 = some suffix3611 := by decide +kernel

private theorem ok_root_8_7_8_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.l suffix3611 = some suffix3612 := by decide +kernel

private theorem ok_root_8_7_8_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.r suffix3612 = some suffix3627 := by decide +kernel

private theorem ok_root_8_7_8_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.l suffix3627 = some suffix3660 := by decide +kernel

private theorem ok_root_8_7_8_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.r suffix3660 = some suffix3693 := by decide +kernel

private theorem ok_root_8_7_8_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.l suffix3693 = some suffix3723 := by decide +kernel

private theorem ok_root_8_7_8_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.r suffix3723 = some suffix3756 := by decide +kernel

private theorem ok_root_8_7_8_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.l suffix3756 = some suffix3757 := by decide +kernel

private theorem ok_root_8_7_8_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.r suffix3757 = some suffix3758 := by decide +kernel

private theorem ok_root_8_7_8_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.l suffix3758 = some suffix3759 := by decide +kernel

private theorem ok_root_8_7_8_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.r suffix3759 = some suffix3760 := by decide +kernel

private theorem ok_root_8_7_8_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.l suffix3760 = some suffix3793 := by decide +kernel

private theorem ok_root_8_7_8_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.r suffix3793 = some suffix3826 := by decide +kernel

private theorem ok_root_8_7_8_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.l suffix3826 = some suffix3852 := by decide +kernel

private theorem ok_root_8_7_8_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.r suffix3852 = some suffix3885 := by decide +kernel

private theorem ok_root_8_7_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_8.l T4_7.r T5_8.r suffix3326 = some suffix3885 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_8.l T4_7.r T5_8.r suffix3327 = some suffix3885
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3490)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3349)
            · exact ok_root_8_7_8_b27_b0
            · exact ok_root_8_7_8_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3377)
            · exact ok_root_8_7_8_b27_b2
            · exact ok_root_8_7_8_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3423)
            · exact ok_root_8_7_8_b27_b4
            · exact ok_root_8_7_8_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3457)
            · exact ok_root_8_7_8_b27_b6
            · exact ok_root_8_7_8_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3494)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3491)
            · exact ok_root_8_7_8_b27_b8
            · exact ok_root_8_7_8_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3493)
            · exact ok_root_8_7_8_b27_b10
            · exact ok_root_8_7_8_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3495)
            · exact ok_root_8_7_8_b27_b12
            · exact ok_root_8_7_8_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
            · exact ok_root_8_7_8_b27_b14
            · exact ok_root_8_7_8_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3756)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3579)
            · exact ok_root_8_7_8_b27_b16
            · exact ok_root_8_7_8_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3612)
            · exact ok_root_8_7_8_b27_b18
            · exact ok_root_8_7_8_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3660)
            · exact ok_root_8_7_8_b27_b20
            · exact ok_root_8_7_8_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3723)
            · exact ok_root_8_7_8_b27_b22
            · exact ok_root_8_7_8_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3760)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3757)
            · exact ok_root_8_7_8_b27_b24
            · exact ok_root_8_7_8_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3759)
            · exact ok_root_8_7_8_b27_b26
            · exact ok_root_8_7_8_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3793)
            · exact ok_root_8_7_8_b27_b28
            · exact ok_root_8_7_8_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3852)
            · exact ok_root_8_7_8_b27_b30
            · exact ok_root_8_7_8_b27_b31

private theorem ok_root_8_7_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_8.r T4_7.l T5_8.l suffix3885 = some suffix4007 := by decide +kernel

private theorem ok_root_8_7_8_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.l suffix4008 = some suffix4009 := by decide +kernel

private theorem ok_root_8_7_8_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.r suffix4009 = some suffix4010 := by decide +kernel

private theorem ok_root_8_7_8_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.l suffix4010 = some suffix4043 := by decide +kernel

private theorem ok_root_8_7_8_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.r suffix4043 = some suffix4076 := by decide +kernel

private theorem ok_root_8_7_8_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.l suffix4076 = some suffix4077 := by decide +kernel

private theorem ok_root_8_7_8_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.r suffix4077 = some suffix4078 := by decide +kernel

private theorem ok_root_8_7_8_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.l suffix4078 = some suffix4079 := by decide +kernel

private theorem ok_root_8_7_8_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.r suffix4079 = some suffix4080 := by decide +kernel

private theorem ok_root_8_7_8_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.l suffix4080 = some suffix4081 := by decide +kernel

private theorem ok_root_8_7_8_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.r suffix4081 = some suffix4082 := by decide +kernel

private theorem ok_root_8_7_8_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.l suffix4082 = some suffix4083 := by decide +kernel

private theorem ok_root_8_7_8_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.r suffix4083 = some suffix4084 := by decide +kernel

private theorem ok_root_8_7_8_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.l suffix4084 = some suffix4085 := by decide +kernel

private theorem ok_root_8_7_8_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.r suffix4085 = some suffix4086 := by decide +kernel

private theorem ok_root_8_7_8_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.l suffix4086 = some suffix4087 := by decide +kernel

private theorem ok_root_8_7_8_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.r suffix4087 = some suffix4088 := by decide +kernel

private theorem ok_root_8_7_8_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.l suffix4088 = some suffix4115 := by decide +kernel

private theorem ok_root_8_7_8_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.r suffix4115 = some suffix4134 := by decide +kernel

private theorem ok_root_8_7_8_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.l suffix4134 = some suffix4167 := by decide +kernel

private theorem ok_root_8_7_8_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.r suffix4167 = some suffix4200 := by decide +kernel

private theorem ok_root_8_7_8_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.l suffix4200 = some suffix4201 := by decide +kernel

private theorem ok_root_8_7_8_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.r suffix4201 = some suffix4202 := by decide +kernel

private theorem ok_root_8_7_8_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.l suffix4202 = some suffix4232 := by decide +kernel

private theorem ok_root_8_7_8_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.r suffix4232 = some suffix4261 := by decide +kernel

private theorem ok_root_8_7_8_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.l suffix4261 = some suffix4287 := by decide +kernel

private theorem ok_root_8_7_8_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.r suffix4287 = some suffix4288 := by decide +kernel

private theorem ok_root_8_7_8_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.l suffix4288 = some suffix4321 := by decide +kernel

private theorem ok_root_8_7_8_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.r suffix4321 = some suffix4354 := by decide +kernel

private theorem ok_root_8_7_8_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.l suffix4354 = some suffix4355 := by decide +kernel

private theorem ok_root_8_7_8_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.r suffix4355 = some suffix4356 := by decide +kernel

private theorem ok_root_8_7_8_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.l suffix4356 = some suffix4389 := by decide +kernel

private theorem ok_root_8_7_8_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.r suffix4389 = some suffix4422 := by decide +kernel

private theorem ok_root_8_7_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_8.r T4_7.l T5_8.r suffix4007 = some suffix4422 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_8.r T4_7.l T5_8.r suffix4008 = some suffix4422
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4088)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4080)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4009)
            · exact ok_root_8_7_8_b29_b0
            · exact ok_root_8_7_8_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
            · exact ok_root_8_7_8_b29_b2
            · exact ok_root_8_7_8_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4077)
            · exact ok_root_8_7_8_b29_b4
            · exact ok_root_8_7_8_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
            · exact ok_root_8_7_8_b29_b6
            · exact ok_root_8_7_8_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4081)
            · exact ok_root_8_7_8_b29_b8
            · exact ok_root_8_7_8_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4083)
            · exact ok_root_8_7_8_b29_b10
            · exact ok_root_8_7_8_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4085)
            · exact ok_root_8_7_8_b29_b12
            · exact ok_root_8_7_8_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4087)
            · exact ok_root_8_7_8_b29_b14
            · exact ok_root_8_7_8_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4261)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4115)
            · exact ok_root_8_7_8_b29_b16
            · exact ok_root_8_7_8_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4167)
            · exact ok_root_8_7_8_b29_b18
            · exact ok_root_8_7_8_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4201)
            · exact ok_root_8_7_8_b29_b20
            · exact ok_root_8_7_8_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4232)
            · exact ok_root_8_7_8_b29_b22
            · exact ok_root_8_7_8_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4287)
            · exact ok_root_8_7_8_b29_b24
            · exact ok_root_8_7_8_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4321)
            · exact ok_root_8_7_8_b29_b26
            · exact ok_root_8_7_8_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4355)
            · exact ok_root_8_7_8_b29_b28
            · exact ok_root_8_7_8_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4389)
            · exact ok_root_8_7_8_b29_b30
            · exact ok_root_8_7_8_b29_b31

private theorem ok_root_8_7_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_8.r T4_7.r T5_8.l suffix4422 = some suffix4518 := by decide +kernel

private theorem ok_root_8_7_8_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.l suffix4519 = some suffix4552 := by decide +kernel

private theorem ok_root_8_7_8_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.r suffix4552 = some suffix4585 := by decide +kernel

private theorem ok_root_8_7_8_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.l suffix4585 = some suffix4586 := by decide +kernel

private theorem ok_root_8_7_8_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.r suffix4586 = some suffix4619 := by decide +kernel

private theorem ok_root_8_7_8_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.l suffix4619 = some suffix4620 := by decide +kernel

private theorem ok_root_8_7_8_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.r suffix4620 = some suffix4653 := by decide +kernel

private theorem ok_root_8_7_8_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.l suffix4653 = some suffix4654 := by decide +kernel

private theorem ok_root_8_7_8_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.r suffix4654 = some suffix4687 := by decide +kernel

private theorem ok_root_8_7_8_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.l suffix4687 = some suffix4720 := by decide +kernel

private theorem ok_root_8_7_8_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.r suffix4720 = some suffix4753 := by decide +kernel

private theorem ok_root_8_7_8_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.l suffix4753 = some suffix4754 := by decide +kernel

private theorem ok_root_8_7_8_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.r suffix4754 = some suffix4787 := by decide +kernel

private theorem ok_root_8_7_8_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.l suffix4787 = some suffix4788 := by decide +kernel

private theorem ok_root_8_7_8_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.r suffix4788 = some suffix4821 := by decide +kernel

private theorem ok_root_8_7_8_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.l suffix4821 = some suffix4822 := by decide +kernel

private theorem ok_root_8_7_8_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.r suffix4822 = some suffix4855 := by decide +kernel

private theorem ok_root_8_7_8_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.l suffix4855 = some suffix4888 := by decide +kernel

private theorem ok_root_8_7_8_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.r suffix4888 = some suffix4921 := by decide +kernel

private theorem ok_root_8_7_8_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.l suffix4921 = some suffix4954 := by decide +kernel

private theorem ok_root_8_7_8_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.r suffix4954 = some suffix4987 := by decide +kernel

private theorem ok_root_8_7_8_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.l suffix4987 = some suffix5020 := by decide +kernel

private theorem ok_root_8_7_8_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.r suffix5020 = some suffix5053 := by decide +kernel

private theorem ok_root_8_7_8_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.l suffix5053 = some suffix5086 := by decide +kernel

private theorem ok_root_8_7_8_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.r suffix5086 = some suffix5119 := by decide +kernel

private theorem ok_root_8_7_8_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.l suffix5119 = some suffix5152 := by decide +kernel

private theorem ok_root_8_7_8_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.r suffix5152 = some suffix5185 := by decide +kernel

private theorem ok_root_8_7_8_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.l suffix5185 = some suffix5218 := by decide +kernel

private theorem ok_root_8_7_8_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.r suffix5218 = some suffix5251 := by decide +kernel

private theorem ok_root_8_7_8_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.l suffix5251 = some suffix5284 := by decide +kernel

private theorem ok_root_8_7_8_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.r suffix5284 = some suffix5317 := by decide +kernel

private theorem ok_root_8_7_8_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.l suffix5317 = some suffix5350 := by decide +kernel

private theorem ok_root_8_7_8_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.r suffix5350 = some suffix5383 := by decide +kernel

private theorem ok_root_8_7_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_8.r T4_7.r T5_8.r suffix4518 = some suffix5383 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_8.r T4_7.r T5_8.r suffix4519 = some suffix5383
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4855)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4687)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4552)
            · exact ok_root_8_7_8_b31_b0
            · exact ok_root_8_7_8_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4586)
            · exact ok_root_8_7_8_b31_b2
            · exact ok_root_8_7_8_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4620)
            · exact ok_root_8_7_8_b31_b4
            · exact ok_root_8_7_8_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4654)
            · exact ok_root_8_7_8_b31_b6
            · exact ok_root_8_7_8_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4787)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4720)
            · exact ok_root_8_7_8_b31_b8
            · exact ok_root_8_7_8_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4754)
            · exact ok_root_8_7_8_b31_b10
            · exact ok_root_8_7_8_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4788)
            · exact ok_root_8_7_8_b31_b12
            · exact ok_root_8_7_8_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4822)
            · exact ok_root_8_7_8_b31_b14
            · exact ok_root_8_7_8_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4888)
            · exact ok_root_8_7_8_b31_b16
            · exact ok_root_8_7_8_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4954)
            · exact ok_root_8_7_8_b31_b18
            · exact ok_root_8_7_8_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5020)
            · exact ok_root_8_7_8_b31_b20
            · exact ok_root_8_7_8_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5086)
            · exact ok_root_8_7_8_b31_b22
            · exact ok_root_8_7_8_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5152)
            · exact ok_root_8_7_8_b31_b24
            · exact ok_root_8_7_8_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5218)
            · exact ok_root_8_7_8_b31_b26
            · exact ok_root_8_7_8_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5284)
            · exact ok_root_8_7_8_b31_b28
            · exact ok_root_8_7_8_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5350)
            · exact ok_root_8_7_8_b31_b30
            · exact ok_root_8_7_8_b31_b31

private theorem ok_root_8_7_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_8.v).add T4_7.v).add T5_8.v) T1_4 T2_11 T3_8 T4_7 T5_8 suffix395 = some suffix5383 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_11 T3_8 T4_7 T5_8 suffix396 = some suffix5383
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix979)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix826)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix397)
            · exact ok_root_8_7_8_b0
            · exact ok_root_8_7_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix458)
            · exact ok_root_8_7_8_b2
            · exact ok_root_8_7_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
            · exact ok_root_8_7_8_b4
            · exact ok_root_8_7_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_8_7_8_b6
            · exact ok_root_8_7_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix862)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
            · exact ok_root_8_7_8_b8
            · exact ok_root_8_7_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
            · exact ok_root_8_7_8_b10
            · exact ok_root_8_7_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix863)
            · exact ok_root_8_7_8_b12
            · exact ok_root_8_7_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix883)
            · exact ok_root_8_7_8_b14
            · exact ok_root_8_7_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2713)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2142)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1012)
            · exact ok_root_8_7_8_b16
            · exact ok_root_8_7_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
            · exact ok_root_8_7_8_b18
            · exact ok_root_8_7_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
            · exact ok_root_8_7_8_b20
            · exact ok_root_8_7_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2282)
            · exact ok_root_8_7_8_b22
            · exact ok_root_8_7_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
            · exact ok_root_8_7_8_b24
            · exact ok_root_8_7_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3326)
            · exact ok_root_8_7_8_b26
            · exact ok_root_8_7_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
            · exact ok_root_8_7_8_b28
            · exact ok_root_8_7_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4518)
            · exact ok_root_8_7_8_b30
            · exact ok_root_8_7_8_b31

private theorem ok_root_8_7_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.l T4_7.l T5_9.l suffix5384 = some suffix5397 := by decide +kernel

private theorem ok_root_8_7_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.l T4_7.l T5_9.r suffix5397 = some suffix5398 := by decide +kernel

private theorem ok_root_8_7_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.l T4_7.r T5_9.l suffix5398 = some suffix5520 := by decide +kernel

private theorem ok_root_8_7_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.l T4_7.r T5_9.r suffix5520 = some suffix5521 := by decide +kernel

private theorem ok_root_8_7_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.r T4_7.l T5_9.l suffix5521 = some suffix5522 := by decide +kernel

private theorem ok_root_8_7_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.r T4_7.l T5_9.r suffix5522 = some suffix5522 := by decide +kernel

private theorem ok_root_8_7_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.r T4_7.r T5_9.l suffix5522 = some suffix5640 := by decide +kernel

private theorem ok_root_8_7_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.r T4_7.r T5_9.r suffix5640 = some suffix5641 := by decide +kernel

private theorem ok_root_8_7_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.l T4_7.l T5_9.l suffix5641 = some suffix5645 := by decide +kernel

private theorem ok_root_8_7_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.l T4_7.l T5_9.r suffix5645 = some suffix5645 := by decide +kernel

private theorem ok_root_8_7_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.l T4_7.r T5_9.l suffix5645 = some suffix5667 := by decide +kernel

private theorem ok_root_8_7_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.l T4_7.r T5_9.r suffix5667 = some suffix5668 := by decide +kernel

private theorem ok_root_8_7_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.r T4_7.l T5_9.l suffix5668 = some suffix5669 := by decide +kernel

private theorem ok_root_8_7_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.r T4_7.l T5_9.r suffix5669 = some suffix5669 := by decide +kernel

private theorem ok_root_8_7_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.r T4_7.r T5_9.l suffix5669 = some suffix5757 := by decide +kernel

private theorem ok_root_8_7_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.r T4_7.r T5_9.r suffix5757 = some suffix5758 := by decide +kernel

private theorem ok_root_8_7_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.l T4_7.l T5_9.l suffix5758 = some suffix5828 := by decide +kernel

private theorem ok_root_8_7_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.l T4_7.l T5_9.r suffix5828 = some suffix5829 := by decide +kernel

private theorem ok_root_8_7_9_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.l T5_9.l.l suffix5830 = some suffix5831 := by decide +kernel

private theorem ok_root_8_7_9_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.l T5_9.l.r suffix5831 = some suffix5832 := by decide +kernel

private theorem ok_root_8_7_9_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.r T5_9.l.l suffix5832 = some suffix5833 := by decide +kernel

private theorem ok_root_8_7_9_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.r T5_9.l.r suffix5833 = some suffix5834 := by decide +kernel

private theorem ok_root_8_7_9_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.l T5_9.l.l suffix5834 = some suffix5859 := by decide +kernel

private theorem ok_root_8_7_9_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.l T5_9.l.r suffix5859 = some suffix5860 := by decide +kernel

private theorem ok_root_8_7_9_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.r T5_9.l.l suffix5860 = some suffix5882 := by decide +kernel

private theorem ok_root_8_7_9_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.r T5_9.l.r suffix5882 = some suffix5883 := by decide +kernel

private theorem ok_root_8_7_9_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.l T5_9.l.l suffix5883 = some suffix5908 := by decide +kernel

private theorem ok_root_8_7_9_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.l T5_9.l.r suffix5908 = some suffix5909 := by decide +kernel

private theorem ok_root_8_7_9_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.r T5_9.l.l suffix5909 = some suffix5924 := by decide +kernel

private theorem ok_root_8_7_9_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.r T5_9.l.r suffix5924 = some suffix5925 := by decide +kernel

private theorem ok_root_8_7_9_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.l T5_9.l.l suffix5925 = some suffix5958 := by decide +kernel

private theorem ok_root_8_7_9_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.l T5_9.l.r suffix5958 = some suffix5959 := by decide +kernel

private theorem ok_root_8_7_9_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.r T5_9.l.l suffix5959 = some suffix5992 := by decide +kernel

private theorem ok_root_8_7_9_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.r T5_9.l.r suffix5992 = some suffix6012 := by decide +kernel

private theorem ok_root_8_7_9_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.l T5_9.l.l suffix6012 = some suffix6013 := by decide +kernel

private theorem ok_root_8_7_9_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.l T5_9.l.r suffix6013 = some suffix6013 := by decide +kernel

private theorem ok_root_8_7_9_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.r T5_9.l.l suffix6013 = some suffix6014 := by decide +kernel

private theorem ok_root_8_7_9_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.r T5_9.l.r suffix6014 = some suffix6014 := by decide +kernel

private theorem ok_root_8_7_9_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.l T5_9.l.l suffix6014 = some suffix6025 := by decide +kernel

private theorem ok_root_8_7_9_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.l T5_9.l.r suffix6025 = some suffix6026 := by decide +kernel

private theorem ok_root_8_7_9_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.r T5_9.l.l suffix6026 = some suffix6035 := by decide +kernel

private theorem ok_root_8_7_9_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.r T5_9.l.r suffix6035 = some suffix6036 := by decide +kernel

private theorem ok_root_8_7_9_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.l T5_9.l.l suffix6036 = some suffix6052 := by decide +kernel

private theorem ok_root_8_7_9_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.l T5_9.l.r suffix6052 = some suffix6053 := by decide +kernel

private theorem ok_root_8_7_9_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.r T5_9.l.l suffix6053 = some suffix6060 := by decide +kernel

private theorem ok_root_8_7_9_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.r T5_9.l.r suffix6060 = some suffix6061 := by decide +kernel

private theorem ok_root_8_7_9_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.l T5_9.l.l suffix6061 = some suffix6094 := by decide +kernel

private theorem ok_root_8_7_9_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.l T5_9.l.r suffix6094 = some suffix6095 := by decide +kernel

private theorem ok_root_8_7_9_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.r T5_9.l.l suffix6095 = some suffix6127 := by decide +kernel

private theorem ok_root_8_7_9_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.r T5_9.l.r suffix6127 = some suffix6138 := by decide +kernel

private theorem ok_root_8_7_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.l T4_7.r T5_9.l suffix5829 = some suffix6138 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.l T3_8.l T4_7.r T5_9.l suffix5830 = some suffix6138
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6012)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5883)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5834)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5831)
            · exact ok_root_8_7_9_b18_b0
            · exact ok_root_8_7_9_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5833)
            · exact ok_root_8_7_9_b18_b2
            · exact ok_root_8_7_9_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5859)
            · exact ok_root_8_7_9_b18_b4
            · exact ok_root_8_7_9_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5882)
            · exact ok_root_8_7_9_b18_b6
            · exact ok_root_8_7_9_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5908)
            · exact ok_root_8_7_9_b18_b8
            · exact ok_root_8_7_9_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5924)
            · exact ok_root_8_7_9_b18_b10
            · exact ok_root_8_7_9_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5958)
            · exact ok_root_8_7_9_b18_b12
            · exact ok_root_8_7_9_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5992)
            · exact ok_root_8_7_9_b18_b14
            · exact ok_root_8_7_9_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6036)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6014)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6013)
            · exact ok_root_8_7_9_b18_b16
            · exact ok_root_8_7_9_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6014)
            · exact ok_root_8_7_9_b18_b18
            · exact ok_root_8_7_9_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6025)
            · exact ok_root_8_7_9_b18_b20
            · exact ok_root_8_7_9_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6035)
            · exact ok_root_8_7_9_b18_b22
            · exact ok_root_8_7_9_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6052)
            · exact ok_root_8_7_9_b18_b24
            · exact ok_root_8_7_9_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6060)
            · exact ok_root_8_7_9_b18_b26
            · exact ok_root_8_7_9_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6094)
            · exact ok_root_8_7_9_b18_b28
            · exact ok_root_8_7_9_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6127)
            · exact ok_root_8_7_9_b18_b30
            · exact ok_root_8_7_9_b18_b31

private theorem ok_root_8_7_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.l T4_7.r T5_9.r suffix6138 = some suffix6139 := by decide +kernel

private theorem ok_root_8_7_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.r T4_7.l T5_9.l suffix6139 = some suffix6150 := by decide +kernel

private theorem ok_root_8_7_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.r T4_7.l T5_9.r suffix6150 = some suffix6150 := by decide +kernel

private theorem ok_root_8_7_9_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.l T5_9.l.l suffix6151 = some suffix6168 := by decide +kernel

private theorem ok_root_8_7_9_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.l T5_9.l.r suffix6168 = some suffix6169 := by decide +kernel

private theorem ok_root_8_7_9_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.r T5_9.l.l suffix6169 = some suffix6189 := by decide +kernel

private theorem ok_root_8_7_9_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.r T5_9.l.r suffix6189 = some suffix6190 := by decide +kernel

private theorem ok_root_8_7_9_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.l T5_9.l.l suffix6190 = some suffix6191 := by decide +kernel

private theorem ok_root_8_7_9_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.l T5_9.l.r suffix6191 = some suffix6191 := by decide +kernel

private theorem ok_root_8_7_9_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.r T5_9.l.l suffix6191 = some suffix6198 := by decide +kernel

private theorem ok_root_8_7_9_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.r T5_9.l.r suffix6198 = some suffix6199 := by decide +kernel

private theorem ok_root_8_7_9_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.l T5_9.l.l suffix6199 = some suffix6232 := by decide +kernel

private theorem ok_root_8_7_9_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.l T5_9.l.r suffix6232 = some suffix6233 := by decide +kernel

private theorem ok_root_8_7_9_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.r T5_9.l.l suffix6233 = some suffix6266 := by decide +kernel

private theorem ok_root_8_7_9_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.r T5_9.l.r suffix6266 = some suffix6294 := by decide +kernel

private theorem ok_root_8_7_9_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.l T5_9.l.l suffix6294 = some suffix6317 := by decide +kernel

private theorem ok_root_8_7_9_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.l T5_9.l.r suffix6317 = some suffix6318 := by decide +kernel

private theorem ok_root_8_7_9_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.r T5_9.l.l suffix6318 = some suffix6351 := by decide +kernel

private theorem ok_root_8_7_9_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.r T5_9.l.r suffix6351 = some suffix6370 := by decide +kernel

private theorem ok_root_8_7_9_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.l T5_9.l.l suffix6370 = some suffix6376 := by decide +kernel

private theorem ok_root_8_7_9_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.l T5_9.l.r suffix6376 = some suffix6377 := by decide +kernel

private theorem ok_root_8_7_9_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.r T5_9.l.l suffix6377 = some suffix6390 := by decide +kernel

private theorem ok_root_8_7_9_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.r T5_9.l.r suffix6390 = some suffix6391 := by decide +kernel

private theorem ok_root_8_7_9_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.l T5_9.l.l suffix6391 = some suffix6392 := by decide +kernel

private theorem ok_root_8_7_9_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.l T5_9.l.r suffix6392 = some suffix6392 := by decide +kernel

private theorem ok_root_8_7_9_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.r T5_9.l.l suffix6392 = some suffix6393 := by decide +kernel

private theorem ok_root_8_7_9_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.r T5_9.l.r suffix6393 = some suffix6394 := by decide +kernel

private theorem ok_root_8_7_9_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.l T5_9.l.l suffix6394 = some suffix6426 := by decide +kernel

private theorem ok_root_8_7_9_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.l T5_9.l.r suffix6426 = some suffix6427 := by decide +kernel

private theorem ok_root_8_7_9_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.r T5_9.l.l suffix6427 = some suffix6460 := by decide +kernel

private theorem ok_root_8_7_9_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.r T5_9.l.r suffix6460 = some suffix6483 := by decide +kernel

private theorem ok_root_8_7_9_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.l T5_9.l.l suffix6483 = some suffix6484 := by decide +kernel

private theorem ok_root_8_7_9_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.l T5_9.l.r suffix6484 = some suffix6485 := by decide +kernel

private theorem ok_root_8_7_9_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.r T5_9.l.l suffix6485 = some suffix6517 := by decide +kernel

private theorem ok_root_8_7_9_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.r T5_9.l.r suffix6517 = some suffix6534 := by decide +kernel

private theorem ok_root_8_7_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.r T4_7.r T5_9.l suffix6150 = some suffix6534 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.l T3_8.r T4_7.r T5_9.l suffix6151 = some suffix6534
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6370)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6199)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6190)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6168)
            · exact ok_root_8_7_9_b22_b0
            · exact ok_root_8_7_9_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6189)
            · exact ok_root_8_7_9_b22_b2
            · exact ok_root_8_7_9_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6191)
            · exact ok_root_8_7_9_b22_b4
            · exact ok_root_8_7_9_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6198)
            · exact ok_root_8_7_9_b22_b6
            · exact ok_root_8_7_9_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6294)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6232)
            · exact ok_root_8_7_9_b22_b8
            · exact ok_root_8_7_9_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6266)
            · exact ok_root_8_7_9_b22_b10
            · exact ok_root_8_7_9_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6317)
            · exact ok_root_8_7_9_b22_b12
            · exact ok_root_8_7_9_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6351)
            · exact ok_root_8_7_9_b22_b14
            · exact ok_root_8_7_9_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6394)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6376)
            · exact ok_root_8_7_9_b22_b16
            · exact ok_root_8_7_9_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6390)
            · exact ok_root_8_7_9_b22_b18
            · exact ok_root_8_7_9_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6392)
            · exact ok_root_8_7_9_b22_b20
            · exact ok_root_8_7_9_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6393)
            · exact ok_root_8_7_9_b22_b22
            · exact ok_root_8_7_9_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6483)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6426)
            · exact ok_root_8_7_9_b22_b24
            · exact ok_root_8_7_9_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6460)
            · exact ok_root_8_7_9_b22_b26
            · exact ok_root_8_7_9_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6484)
            · exact ok_root_8_7_9_b22_b28
            · exact ok_root_8_7_9_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6517)
            · exact ok_root_8_7_9_b22_b30
            · exact ok_root_8_7_9_b22_b31

private theorem ok_root_8_7_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.r T4_7.r T5_9.r suffix6534 = some suffix6535 := by decide +kernel

private theorem ok_root_8_7_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_4.r T2_11.r T3_8.l T4_7.l T5_9.l suffix6535 = some suffix6576 := by decide +kernel

private theorem ok_root_8_7_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_4.r T2_11.r T3_8.l T4_7.l T5_9.r suffix6576 = some suffix6576 := by decide +kernel

private theorem ok_root_8_7_9_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_8.l.l T4_7.r.l T5_9.l.l suffix6577 = some suffix6593 := by decide +kernel

private theorem ok_root_8_7_9_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_8.l.l T4_7.r.l T5_9.l.r suffix6593 = some suffix6594 := by decide +kernel

private theorem ok_root_8_7_9_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_8.l.l T4_7.r.r T5_9.l.l suffix6594 = some suffix6604 := by decide +kernel

private theorem ok_root_8_7_9_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_8.l.l T4_7.r.r T5_9.l.r suffix6604 = some suffix6605 := by decide +kernel

private theorem ok_root_8_7_9_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_8.l.r T4_7.r.l T5_9.l.l suffix6605 = some suffix6638 := by decide +kernel

private theorem ok_root_8_7_9_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_8.l.r T4_7.r.l T5_9.l.r suffix6638 = some suffix6639 := by decide +kernel

private theorem ok_root_8_7_9_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_8.l.r T4_7.r.r T5_9.l.l suffix6639 = some suffix6671 := by decide +kernel

private theorem ok_root_8_7_9_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_8.l.r T4_7.r.r T5_9.l.r suffix6671 = some suffix6672 := by decide +kernel

private theorem ok_root_8_7_9_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_8.l.l T4_7.r.l T5_9.l.l suffix6672 = some suffix6673 := by decide +kernel

private theorem ok_root_8_7_9_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_8.l.l T4_7.r.l T5_9.l.r suffix6673 = some suffix6673 := by decide +kernel

private theorem ok_root_8_7_9_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_8.l.l T4_7.r.r T5_9.l.l suffix6673 = some suffix6674 := by decide +kernel

private theorem ok_root_8_7_9_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_8.l.l T4_7.r.r T5_9.l.r suffix6674 = some suffix6674 := by decide +kernel

private theorem ok_root_8_7_9_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_8.l.r T4_7.r.l T5_9.l.l suffix6674 = some suffix6697 := by decide +kernel

private theorem ok_root_8_7_9_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_8.l.r T4_7.r.l T5_9.l.r suffix6697 = some suffix6698 := by decide +kernel

private theorem ok_root_8_7_9_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_8.l.r T4_7.r.r T5_9.l.l suffix6698 = some suffix6716 := by decide +kernel

private theorem ok_root_8_7_9_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_8.l.r T4_7.r.r T5_9.l.r suffix6716 = some suffix6717 := by decide +kernel

private theorem ok_root_8_7_9_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_8.l.l T4_7.r.l T5_9.l.l suffix6717 = some suffix6734 := by decide +kernel

private theorem ok_root_8_7_9_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_8.l.l T4_7.r.l T5_9.l.r suffix6734 = some suffix6735 := by decide +kernel

private theorem ok_root_8_7_9_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_8.l.l T4_7.r.r T5_9.l.l suffix6735 = some suffix6736 := by decide +kernel

private theorem ok_root_8_7_9_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_8.l.l T4_7.r.r T5_9.l.r suffix6736 = some suffix6737 := by decide +kernel

private theorem ok_root_8_7_9_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_8.l.r T4_7.r.l T5_9.l.l suffix6737 = some suffix6770 := by decide +kernel

private theorem ok_root_8_7_9_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_8.l.r T4_7.r.l T5_9.l.r suffix6770 = some suffix6771 := by decide +kernel

private theorem ok_root_8_7_9_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_8.l.r T4_7.r.r T5_9.l.l suffix6771 = some suffix6804 := by decide +kernel

private theorem ok_root_8_7_9_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_8.l.r T4_7.r.r T5_9.l.r suffix6804 = some suffix6825 := by decide +kernel

private theorem ok_root_8_7_9_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_8.l.l T4_7.r.l T5_9.l.l suffix6825 = some suffix6826 := by decide +kernel

private theorem ok_root_8_7_9_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_8.l.l T4_7.r.l T5_9.l.r suffix6826 = some suffix6826 := by decide +kernel

private theorem ok_root_8_7_9_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_8.l.l T4_7.r.r T5_9.l.l suffix6826 = some suffix6827 := by decide +kernel

private theorem ok_root_8_7_9_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_8.l.l T4_7.r.r T5_9.l.r suffix6827 = some suffix6828 := by decide +kernel

private theorem ok_root_8_7_9_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_8.l.r T4_7.r.l T5_9.l.l suffix6828 = some suffix6859 := by decide +kernel

private theorem ok_root_8_7_9_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_8.l.r T4_7.r.l T5_9.l.r suffix6859 = some suffix6860 := by decide +kernel

private theorem ok_root_8_7_9_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_8.l.r T4_7.r.r T5_9.l.l suffix6860 = some suffix6893 := by decide +kernel

private theorem ok_root_8_7_9_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_8.l.r T4_7.r.r T5_9.l.r suffix6893 = some suffix6894 := by decide +kernel

private theorem ok_root_8_7_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_4.r T2_11.r T3_8.l T4_7.r T5_9.l suffix6576 = some suffix6894 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_8.l T4_7.r T5_9.l suffix6577 = some suffix6894
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6717)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6672)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6593)
            · exact ok_root_8_7_9_b26_b0
            · exact ok_root_8_7_9_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6604)
            · exact ok_root_8_7_9_b26_b2
            · exact ok_root_8_7_9_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6638)
            · exact ok_root_8_7_9_b26_b4
            · exact ok_root_8_7_9_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6671)
            · exact ok_root_8_7_9_b26_b6
            · exact ok_root_8_7_9_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6674)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6673)
            · exact ok_root_8_7_9_b26_b8
            · exact ok_root_8_7_9_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6674)
            · exact ok_root_8_7_9_b26_b10
            · exact ok_root_8_7_9_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6697)
            · exact ok_root_8_7_9_b26_b12
            · exact ok_root_8_7_9_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6716)
            · exact ok_root_8_7_9_b26_b14
            · exact ok_root_8_7_9_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6825)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6734)
            · exact ok_root_8_7_9_b26_b16
            · exact ok_root_8_7_9_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6736)
            · exact ok_root_8_7_9_b26_b18
            · exact ok_root_8_7_9_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6770)
            · exact ok_root_8_7_9_b26_b20
            · exact ok_root_8_7_9_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6804)
            · exact ok_root_8_7_9_b26_b22
            · exact ok_root_8_7_9_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6826)
            · exact ok_root_8_7_9_b26_b24
            · exact ok_root_8_7_9_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6827)
            · exact ok_root_8_7_9_b26_b26
            · exact ok_root_8_7_9_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6859)
            · exact ok_root_8_7_9_b26_b28
            · exact ok_root_8_7_9_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6893)
            · exact ok_root_8_7_9_b26_b30
            · exact ok_root_8_7_9_b26_b31

private theorem ok_root_8_7_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_4.r T2_11.r T3_8.l T4_7.r T5_9.r suffix6894 = some suffix6895 := by decide +kernel

private theorem ok_root_8_7_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_4.r T2_11.r T3_8.r T4_7.l T5_9.l suffix6895 = some suffix6939 := by decide +kernel

private theorem ok_root_8_7_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_4.r T2_11.r T3_8.r T4_7.l T5_9.r suffix6939 = some suffix6940 := by decide +kernel

private theorem ok_root_8_7_9_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.l suffix6941 = some suffix6974 := by decide +kernel

private theorem ok_root_8_7_9_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.r suffix6974 = some suffix6975 := by decide +kernel

private theorem ok_root_8_7_9_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.l suffix6975 = some suffix7008 := by decide +kernel

private theorem ok_root_8_7_9_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.r suffix7008 = some suffix7041 := by decide +kernel

private theorem ok_root_8_7_9_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.l suffix7041 = some suffix7074 := by decide +kernel

private theorem ok_root_8_7_9_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.r suffix7074 = some suffix7075 := by decide +kernel

private theorem ok_root_8_7_9_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.l suffix7075 = some suffix7108 := by decide +kernel

private theorem ok_root_8_7_9_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.r suffix7108 = some suffix7139 := by decide +kernel

private theorem ok_root_8_7_9_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.l suffix7139 = some suffix7171 := by decide +kernel

private theorem ok_root_8_7_9_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.r suffix7171 = some suffix7172 := by decide +kernel

private theorem ok_root_8_7_9_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.l suffix7172 = some suffix7205 := by decide +kernel

private theorem ok_root_8_7_9_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.r suffix7205 = some suffix7206 := by decide +kernel

private theorem ok_root_8_7_9_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.l suffix7206 = some suffix7207 := by decide +kernel

private theorem ok_root_8_7_9_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.r suffix7207 = some suffix7208 := by decide +kernel

private theorem ok_root_8_7_9_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.l suffix7208 = some suffix7241 := by decide +kernel

private theorem ok_root_8_7_9_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.r suffix7241 = some suffix7272 := by decide +kernel

private theorem ok_root_8_7_9_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.l suffix7272 = some suffix7305 := by decide +kernel

private theorem ok_root_8_7_9_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.r suffix7305 = some suffix7306 := by decide +kernel

private theorem ok_root_8_7_9_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.l suffix7306 = some suffix7339 := by decide +kernel

private theorem ok_root_8_7_9_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.r suffix7339 = some suffix7372 := by decide +kernel

private theorem ok_root_8_7_9_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.l suffix7372 = some suffix7405 := by decide +kernel

private theorem ok_root_8_7_9_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.r suffix7405 = some suffix7406 := by decide +kernel

private theorem ok_root_8_7_9_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.l suffix7406 = some suffix7439 := by decide +kernel

private theorem ok_root_8_7_9_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.r suffix7439 = some suffix7472 := by decide +kernel

private theorem ok_root_8_7_9_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.l suffix7472 = some suffix7505 := by decide +kernel

private theorem ok_root_8_7_9_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.r suffix7505 = some suffix7506 := by decide +kernel

private theorem ok_root_8_7_9_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.l suffix7506 = some suffix7539 := by decide +kernel

private theorem ok_root_8_7_9_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.r suffix7539 = some suffix7572 := by decide +kernel

private theorem ok_root_8_7_9_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.l suffix7572 = some suffix7605 := by decide +kernel

private theorem ok_root_8_7_9_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.r suffix7605 = some suffix7606 := by decide +kernel

private theorem ok_root_8_7_9_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.l suffix7606 = some suffix7639 := by decide +kernel

private theorem ok_root_8_7_9_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.r suffix7639 = some suffix7672 := by decide +kernel

private theorem ok_root_8_7_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_4.r T2_11.r T3_8.r T4_7.r T5_9.l suffix6940 = some suffix7672 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_8.r T4_7.r T5_9.l suffix6941 = some suffix7672
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7272)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7139)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6974)
            · exact ok_root_8_7_9_b30_b0
            · exact ok_root_8_7_9_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7008)
            · exact ok_root_8_7_9_b30_b2
            · exact ok_root_8_7_9_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7074)
            · exact ok_root_8_7_9_b30_b4
            · exact ok_root_8_7_9_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7108)
            · exact ok_root_8_7_9_b30_b6
            · exact ok_root_8_7_9_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7171)
            · exact ok_root_8_7_9_b30_b8
            · exact ok_root_8_7_9_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
            · exact ok_root_8_7_9_b30_b10
            · exact ok_root_8_7_9_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7207)
            · exact ok_root_8_7_9_b30_b12
            · exact ok_root_8_7_9_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7241)
            · exact ok_root_8_7_9_b30_b14
            · exact ok_root_8_7_9_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7472)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7372)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7305)
            · exact ok_root_8_7_9_b30_b16
            · exact ok_root_8_7_9_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7339)
            · exact ok_root_8_7_9_b30_b18
            · exact ok_root_8_7_9_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7405)
            · exact ok_root_8_7_9_b30_b20
            · exact ok_root_8_7_9_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7439)
            · exact ok_root_8_7_9_b30_b22
            · exact ok_root_8_7_9_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7572)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7505)
            · exact ok_root_8_7_9_b30_b24
            · exact ok_root_8_7_9_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7539)
            · exact ok_root_8_7_9_b30_b26
            · exact ok_root_8_7_9_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7605)
            · exact ok_root_8_7_9_b30_b28
            · exact ok_root_8_7_9_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7639)
            · exact ok_root_8_7_9_b30_b30
            · exact ok_root_8_7_9_b30_b31

private theorem ok_root_8_7_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_4.r T2_11.r T3_8.r T4_7.r T5_9.r suffix7672 = some suffix7673 := by decide +kernel

private theorem ok_root_8_7_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_8.v).add T4_7.v).add T5_9.v) T1_4 T2_11 T3_8 T4_7 T5_9 suffix5383 = some suffix7673 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_11 T3_8 T4_7 T5_9 suffix5384 = some suffix7673
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5758)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5641)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5397)
            · exact ok_root_8_7_9_b0
            · exact ok_root_8_7_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5520)
            · exact ok_root_8_7_9_b2
            · exact ok_root_8_7_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5522)
            · exact ok_root_8_7_9_b4
            · exact ok_root_8_7_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5640)
            · exact ok_root_8_7_9_b6
            · exact ok_root_8_7_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5645)
            · exact ok_root_8_7_9_b8
            · exact ok_root_8_7_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5667)
            · exact ok_root_8_7_9_b10
            · exact ok_root_8_7_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5669)
            · exact ok_root_8_7_9_b12
            · exact ok_root_8_7_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5757)
            · exact ok_root_8_7_9_b14
            · exact ok_root_8_7_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6535)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5828)
            · exact ok_root_8_7_9_b16
            · exact ok_root_8_7_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6138)
            · exact ok_root_8_7_9_b18
            · exact ok_root_8_7_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6150)
            · exact ok_root_8_7_9_b20
            · exact ok_root_8_7_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6534)
            · exact ok_root_8_7_9_b22
            · exact ok_root_8_7_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6576)
            · exact ok_root_8_7_9_b24
            · exact ok_root_8_7_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6894)
            · exact ok_root_8_7_9_b26
            · exact ok_root_8_7_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6939)
            · exact ok_root_8_7_9_b28
            · exact ok_root_8_7_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7672)
            · exact ok_root_8_7_9_b30
            · exact ok_root_8_7_9_b31

private theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix7673 = some suffix7674 := by decide +kernel

private theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix7674 = some suffix7674 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix382 = some suffix7674 := by
  have h12 : allH [] run_root_8_7 suffix7674 = some suffix7674 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_8.v).add T4_8.v).add v.v) T1_4 T2_11 T3_8 T4_8 v

private theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix7674 = some suffix7675 := by decide +kernel

private theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix7675 = some suffix7675 := by decide +kernel

private theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix7675 = some suffix7675 := by decide +kernel

private theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix7675 = some suffix7675 := by decide +kernel

private theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix7675 = some suffix7675 := by decide +kernel

private theorem ok_root_8_8_5 : run_root_8_8 T5_5 suffix7675 = some suffix7675 := by decide +kernel

private theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix7675 = some suffix7675 := by decide +kernel

private theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix7675 = some suffix7676 := by decide +kernel

private theorem ok_root_8_8_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.l T4_8.l T5_8.l suffix7677 = some suffix7678 := by decide +kernel

private theorem ok_root_8_8_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.l T4_8.l T5_8.r suffix7678 = some suffix7685 := by decide +kernel

private theorem ok_root_8_8_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.l T4_8.r T5_8.l suffix7685 = some suffix7685 := by decide +kernel

private theorem ok_root_8_8_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.l T4_8.r T5_8.r suffix7685 = some suffix7685 := by decide +kernel

private theorem ok_root_8_8_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.r T4_8.l T5_8.l suffix7685 = some suffix7686 := by decide +kernel

private theorem ok_root_8_8_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.r T4_8.l T5_8.r suffix7686 = some suffix7729 := by decide +kernel

private theorem ok_root_8_8_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_8.r T4_8.r T5_8.l suffix7729 = some suffix7729 := by decide +kernel

private theorem ok_root_8_8_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_8.r T4_8.r T5_8.r suffix7729 = some suffix7730 := by decide +kernel

private theorem ok_root_8_8_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.l T4_8.l T5_8.l suffix7730 = some suffix7730 := by decide +kernel

private theorem ok_root_8_8_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.l T4_8.l T5_8.r suffix7730 = some suffix7734 := by decide +kernel

private theorem ok_root_8_8_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.l T4_8.r T5_8.l suffix7734 = some suffix7734 := by decide +kernel

private theorem ok_root_8_8_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.l T4_8.r T5_8.r suffix7734 = some suffix7734 := by decide +kernel

private theorem ok_root_8_8_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.r T4_8.l T5_8.l suffix7734 = some suffix7735 := by decide +kernel

private theorem ok_root_8_8_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.r T4_8.l T5_8.r suffix7735 = some suffix7779 := by decide +kernel

private theorem ok_root_8_8_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_8.r T4_8.r T5_8.l suffix7779 = some suffix7779 := by decide +kernel

private theorem ok_root_8_8_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_8.r T4_8.r T5_8.r suffix7779 = some suffix7780 := by decide +kernel

private theorem ok_root_8_8_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.l T4_8.l T5_8.l suffix7780 = some suffix7781 := by decide +kernel

private theorem ok_root_8_8_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.l T4_8.l T5_8.r suffix7781 = some suffix7814 := by decide +kernel

private theorem ok_root_8_8_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.l T4_8.r T5_8.l suffix7814 = some suffix7814 := by decide +kernel

private theorem ok_root_8_8_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.l T4_8.r T5_8.r suffix7814 = some suffix7814 := by decide +kernel

private theorem ok_root_8_8_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.r T4_8.l T5_8.l suffix7814 = some suffix7815 := by decide +kernel

private theorem ok_root_8_8_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.r T4_8.l T5_8.r suffix7815 = some suffix7938 := by decide +kernel

private theorem ok_root_8_8_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.r T4_8.r T5_8.l suffix7938 = some suffix7938 := by decide +kernel

private theorem ok_root_8_8_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.r T4_8.r T5_8.r suffix7938 = some suffix7939 := by decide +kernel

private theorem ok_root_8_8_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_8.l T4_8.l T5_8.l suffix7939 = some suffix7940 := by decide +kernel

private theorem ok_root_8_8_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_8.l T4_8.l T5_8.r suffix7940 = some suffix7976 := by decide +kernel

private theorem ok_root_8_8_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_8.l T4_8.r T5_8.l suffix7976 = some suffix7976 := by decide +kernel

private theorem ok_root_8_8_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_8.l T4_8.r T5_8.r suffix7976 = some suffix7976 := by decide +kernel

private theorem ok_root_8_8_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_8.r T4_8.l T5_8.l suffix7976 = some suffix7985 := by decide +kernel

private theorem ok_root_8_8_8_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_8.l.l T5_8.r.l suffix7986 = some suffix7987 := by decide +kernel

private theorem ok_root_8_8_8_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_8.l.l T5_8.r.r suffix7987 = some suffix8020 := by decide +kernel

private theorem ok_root_8_8_8_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_8.l.r T5_8.r.l suffix8020 = some suffix8021 := by decide +kernel

private theorem ok_root_8_8_8_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_8.l.r T5_8.r.r suffix8021 = some suffix8022 := by decide +kernel

private theorem ok_root_8_8_8_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_8.l.l T5_8.r.l suffix8022 = some suffix8023 := by decide +kernel

private theorem ok_root_8_8_8_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_8.l.l T5_8.r.r suffix8023 = some suffix8056 := by decide +kernel

private theorem ok_root_8_8_8_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_8.l.r T5_8.r.l suffix8056 = some suffix8057 := by decide +kernel

private theorem ok_root_8_8_8_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_8.l.r T5_8.r.r suffix8057 = some suffix8058 := by decide +kernel

private theorem ok_root_8_8_8_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_8.l.l T5_8.r.l suffix8058 = some suffix8059 := by decide +kernel

private theorem ok_root_8_8_8_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_8.l.l T5_8.r.r suffix8059 = some suffix8090 := by decide +kernel

private theorem ok_root_8_8_8_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_8.l.r T5_8.r.l suffix8090 = some suffix8090 := by decide +kernel

private theorem ok_root_8_8_8_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_8.l.r T5_8.r.r suffix8090 = some suffix8091 := by decide +kernel

private theorem ok_root_8_8_8_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_8.l.l T5_8.r.l suffix8091 = some suffix8092 := by decide +kernel

private theorem ok_root_8_8_8_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_8.l.l T5_8.r.r suffix8092 = some suffix8125 := by decide +kernel

private theorem ok_root_8_8_8_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_8.l.r T5_8.r.l suffix8125 = some suffix8126 := by decide +kernel

private theorem ok_root_8_8_8_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_8.l.r T5_8.r.r suffix8126 = some suffix8127 := by decide +kernel

private theorem ok_root_8_8_8_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_8.l.l T5_8.r.l suffix8127 = some suffix8128 := by decide +kernel

private theorem ok_root_8_8_8_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_8.l.l T5_8.r.r suffix8128 = some suffix8161 := by decide +kernel

private theorem ok_root_8_8_8_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_8.l.r T5_8.r.l suffix8161 = some suffix8162 := by decide +kernel

private theorem ok_root_8_8_8_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_8.l.r T5_8.r.r suffix8162 = some suffix8163 := by decide +kernel

private theorem ok_root_8_8_8_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_8.l.l T5_8.r.l suffix8163 = some suffix8164 := by decide +kernel

private theorem ok_root_8_8_8_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_8.l.l T5_8.r.r suffix8164 = some suffix8197 := by decide +kernel

private theorem ok_root_8_8_8_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_8.l.r T5_8.r.l suffix8197 = some suffix8198 := by decide +kernel

private theorem ok_root_8_8_8_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_8.l.r T5_8.r.r suffix8198 = some suffix8199 := by decide +kernel

private theorem ok_root_8_8_8_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_8.l.l T5_8.r.l suffix8199 = some suffix8200 := by decide +kernel

private theorem ok_root_8_8_8_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_8.l.l T5_8.r.r suffix8200 = some suffix8233 := by decide +kernel

private theorem ok_root_8_8_8_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_8.l.r T5_8.r.l suffix8233 = some suffix8234 := by decide +kernel

private theorem ok_root_8_8_8_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_8.l.r T5_8.r.r suffix8234 = some suffix8235 := by decide +kernel

private theorem ok_root_8_8_8_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_8.l.l T5_8.r.l suffix8235 = some suffix8268 := by decide +kernel

private theorem ok_root_8_8_8_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_8.l.l T5_8.r.r suffix8268 = some suffix8301 := by decide +kernel

private theorem ok_root_8_8_8_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_8.l.r T5_8.r.l suffix8301 = some suffix8302 := by decide +kernel

private theorem ok_root_8_8_8_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_8.l.r T5_8.r.r suffix8302 = some suffix8303 := by decide +kernel

private theorem ok_root_8_8_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_8.r T4_8.l T5_8.r suffix7985 = some suffix8303 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_8.r T4_8.l T5_8.r suffix7986 = some suffix8303
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8127)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8058)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7987)
            · exact ok_root_8_8_8_b29_b0
            · exact ok_root_8_8_8_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8021)
            · exact ok_root_8_8_8_b29_b2
            · exact ok_root_8_8_8_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8023)
            · exact ok_root_8_8_8_b29_b4
            · exact ok_root_8_8_8_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8057)
            · exact ok_root_8_8_8_b29_b6
            · exact ok_root_8_8_8_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8091)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8059)
            · exact ok_root_8_8_8_b29_b8
            · exact ok_root_8_8_8_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8090)
            · exact ok_root_8_8_8_b29_b10
            · exact ok_root_8_8_8_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8092)
            · exact ok_root_8_8_8_b29_b12
            · exact ok_root_8_8_8_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8126)
            · exact ok_root_8_8_8_b29_b14
            · exact ok_root_8_8_8_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8199)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8163)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8128)
            · exact ok_root_8_8_8_b29_b16
            · exact ok_root_8_8_8_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8162)
            · exact ok_root_8_8_8_b29_b18
            · exact ok_root_8_8_8_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8164)
            · exact ok_root_8_8_8_b29_b20
            · exact ok_root_8_8_8_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8198)
            · exact ok_root_8_8_8_b29_b22
            · exact ok_root_8_8_8_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8200)
            · exact ok_root_8_8_8_b29_b24
            · exact ok_root_8_8_8_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8234)
            · exact ok_root_8_8_8_b29_b26
            · exact ok_root_8_8_8_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8268)
            · exact ok_root_8_8_8_b29_b28
            · exact ok_root_8_8_8_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8302)
            · exact ok_root_8_8_8_b29_b30
            · exact ok_root_8_8_8_b29_b31

private theorem ok_root_8_8_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_8.r T4_8.r T5_8.l suffix8303 = some suffix8303 := by decide +kernel

private theorem ok_root_8_8_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_8.r T4_8.r T5_8.r suffix8303 = some suffix8304 := by decide +kernel

private theorem ok_root_8_8_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_8.v).add T4_8.v).add T5_8.v) T1_4 T2_11 T3_8 T4_8 T5_8 suffix7676 = some suffix8304 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_11 T3_8 T4_8 T5_8 suffix7677 = some suffix8304
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7780)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7730)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7685)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7678)
            · exact ok_root_8_8_8_b0
            · exact ok_root_8_8_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7685)
            · exact ok_root_8_8_8_b2
            · exact ok_root_8_8_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7686)
            · exact ok_root_8_8_8_b4
            · exact ok_root_8_8_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7729)
            · exact ok_root_8_8_8_b6
            · exact ok_root_8_8_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7734)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7730)
            · exact ok_root_8_8_8_b8
            · exact ok_root_8_8_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7734)
            · exact ok_root_8_8_8_b10
            · exact ok_root_8_8_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7735)
            · exact ok_root_8_8_8_b12
            · exact ok_root_8_8_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7779)
            · exact ok_root_8_8_8_b14
            · exact ok_root_8_8_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7939)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7814)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7781)
            · exact ok_root_8_8_8_b16
            · exact ok_root_8_8_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7814)
            · exact ok_root_8_8_8_b18
            · exact ok_root_8_8_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7815)
            · exact ok_root_8_8_8_b20
            · exact ok_root_8_8_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7938)
            · exact ok_root_8_8_8_b22
            · exact ok_root_8_8_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7976)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7940)
            · exact ok_root_8_8_8_b24
            · exact ok_root_8_8_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7976)
            · exact ok_root_8_8_8_b26
            · exact ok_root_8_8_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7985)
            · exact ok_root_8_8_8_b28
            · exact ok_root_8_8_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8303)
            · exact ok_root_8_8_8_b30
            · exact ok_root_8_8_8_b31

private theorem ok_root_8_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.l T4_8.l T5_9.l suffix8305 = some suffix8326 := by decide +kernel

private theorem ok_root_8_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.l T4_8.l T5_9.r suffix8326 = some suffix8327 := by decide +kernel

private theorem ok_root_8_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.l T4_8.r T5_9.l suffix8327 = some suffix8328 := by decide +kernel

private theorem ok_root_8_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.l T4_8.r T5_9.r suffix8328 = some suffix8329 := by decide +kernel

private theorem ok_root_8_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.r T4_8.l T5_9.l suffix8329 = some suffix8440 := by decide +kernel

private theorem ok_root_8_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.r T4_8.l T5_9.r suffix8440 = some suffix8441 := by decide +kernel

private theorem ok_root_8_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.r T4_8.r T5_9.l suffix8441 = some suffix8442 := by decide +kernel

private theorem ok_root_8_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.r T4_8.r T5_9.r suffix8442 = some suffix8443 := by decide +kernel

private theorem ok_root_8_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.l T4_8.l T5_9.l suffix8443 = some suffix8448 := by decide +kernel

private theorem ok_root_8_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.l T4_8.l T5_9.r suffix8448 = some suffix8449 := by decide +kernel

private theorem ok_root_8_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.l T4_8.r T5_9.l suffix8449 = some suffix8449 := by decide +kernel

private theorem ok_root_8_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.l T4_8.r T5_9.r suffix8449 = some suffix8449 := by decide +kernel

private theorem ok_root_8_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.r T4_8.l T5_9.l suffix8449 = some suffix8658 := by decide +kernel

private theorem ok_root_8_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.r T4_8.l T5_9.r suffix8658 = some suffix8665 := by decide +kernel

private theorem ok_root_8_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.r T4_8.r T5_9.l suffix8665 = some suffix8670 := by decide +kernel

private theorem ok_root_8_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.r T4_8.r T5_9.r suffix8670 = some suffix8672 := by decide +kernel

private theorem ok_root_8_8_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.l T4_8.l T5_9.l suffix8672 = some suffix8745 := by decide +kernel

private theorem ok_root_8_8_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.l T4_8.l T5_9.r suffix8745 = some suffix8748 := by decide +kernel

private theorem ok_root_8_8_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.l T4_8.r T5_9.l suffix8748 = some suffix8749 := by decide +kernel

private theorem ok_root_8_8_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.l T4_8.r T5_9.r suffix8749 = some suffix8750 := by decide +kernel

private theorem ok_root_8_8_9_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_8.l.l T5_9.l.l suffix8751 = some suffix8762 := by decide +kernel

private theorem ok_root_8_8_9_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_8.l.l T5_9.l.r suffix8762 = some suffix8763 := by decide +kernel

private theorem ok_root_8_8_9_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_8.l.r T5_9.l.l suffix8763 = some suffix8764 := by decide +kernel

private theorem ok_root_8_8_9_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_8.l.r T5_9.l.r suffix8764 = some suffix8765 := by decide +kernel

private theorem ok_root_8_8_9_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_8.l.l T5_9.l.l suffix8765 = some suffix8766 := by decide +kernel

private theorem ok_root_8_8_9_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_8.l.l T5_9.l.r suffix8766 = some suffix8767 := by decide +kernel

private theorem ok_root_8_8_9_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_8.l.r T5_9.l.l suffix8767 = some suffix8768 := by decide +kernel

private theorem ok_root_8_8_9_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_8.l.r T5_9.l.r suffix8768 = some suffix8769 := by decide +kernel

private theorem ok_root_8_8_9_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_8.l.l T5_9.l.l suffix8769 = some suffix8802 := by decide +kernel

private theorem ok_root_8_8_9_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_8.l.l T5_9.l.r suffix8802 = some suffix8832 := by decide +kernel

private theorem ok_root_8_8_9_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_8.l.r T5_9.l.l suffix8832 = some suffix8844 := by decide +kernel

private theorem ok_root_8_8_9_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_8.l.r T5_9.l.r suffix8844 = some suffix8853 := by decide +kernel

private theorem ok_root_8_8_9_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_8.l.l T5_9.l.l suffix8853 = some suffix8886 := by decide +kernel

private theorem ok_root_8_8_9_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_8.l.l T5_9.l.r suffix8886 = some suffix8913 := by decide +kernel

private theorem ok_root_8_8_9_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_8.l.r T5_9.l.l suffix8913 = some suffix8933 := by decide +kernel

private theorem ok_root_8_8_9_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_8.l.r T5_9.l.r suffix8933 = some suffix8952 := by decide +kernel

private theorem ok_root_8_8_9_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_8.l.l T5_9.l.l suffix8952 = some suffix8953 := by decide +kernel

private theorem ok_root_8_8_9_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_8.l.l T5_9.l.r suffix8953 = some suffix8954 := by decide +kernel

private theorem ok_root_8_8_9_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_8.l.r T5_9.l.l suffix8954 = some suffix8954 := by decide +kernel

private theorem ok_root_8_8_9_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_8.l.r T5_9.l.r suffix8954 = some suffix8954 := by decide +kernel

private theorem ok_root_8_8_9_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_8.l.l T5_9.l.l suffix8954 = some suffix8955 := by decide +kernel

private theorem ok_root_8_8_9_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_8.l.l T5_9.l.r suffix8955 = some suffix8956 := by decide +kernel

private theorem ok_root_8_8_9_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_8.l.r T5_9.l.l suffix8956 = some suffix8957 := by decide +kernel

private theorem ok_root_8_8_9_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_8.l.r T5_9.l.r suffix8957 = some suffix8957 := by decide +kernel

private theorem ok_root_8_8_9_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_8.l.l T5_9.l.l suffix8957 = some suffix8988 := by decide +kernel

private theorem ok_root_8_8_9_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_8.l.l T5_9.l.r suffix8988 = some suffix9010 := by decide +kernel

private theorem ok_root_8_8_9_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_8.l.r T5_9.l.l suffix9010 = some suffix9011 := by decide +kernel

private theorem ok_root_8_8_9_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_8.l.r T5_9.l.r suffix9011 = some suffix9012 := by decide +kernel

private theorem ok_root_8_8_9_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_8.l.l T5_9.l.l suffix9012 = some suffix9045 := by decide +kernel

private theorem ok_root_8_8_9_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_8.l.l T5_9.l.r suffix9045 = some suffix9068 := by decide +kernel

private theorem ok_root_8_8_9_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_8.l.r T5_9.l.l suffix9068 = some suffix9087 := by decide +kernel

private theorem ok_root_8_8_9_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_8.l.r T5_9.l.r suffix9087 = some suffix9101 := by decide +kernel

private theorem ok_root_8_8_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.r T4_8.l T5_9.l suffix8750 = some suffix9101 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.l T3_8.r T4_8.l T5_9.l suffix8751 = some suffix9101
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8952)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8769)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8762)
            · exact ok_root_8_8_9_b20_b0
            · exact ok_root_8_8_9_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8764)
            · exact ok_root_8_8_9_b20_b2
            · exact ok_root_8_8_9_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8766)
            · exact ok_root_8_8_9_b20_b4
            · exact ok_root_8_8_9_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8768)
            · exact ok_root_8_8_9_b20_b6
            · exact ok_root_8_8_9_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8853)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8802)
            · exact ok_root_8_8_9_b20_b8
            · exact ok_root_8_8_9_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8844)
            · exact ok_root_8_8_9_b20_b10
            · exact ok_root_8_8_9_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8886)
            · exact ok_root_8_8_9_b20_b12
            · exact ok_root_8_8_9_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8933)
            · exact ok_root_8_8_9_b20_b14
            · exact ok_root_8_8_9_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8957)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8954)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8953)
            · exact ok_root_8_8_9_b20_b16
            · exact ok_root_8_8_9_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8954)
            · exact ok_root_8_8_9_b20_b18
            · exact ok_root_8_8_9_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8955)
            · exact ok_root_8_8_9_b20_b20
            · exact ok_root_8_8_9_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8957)
            · exact ok_root_8_8_9_b20_b22
            · exact ok_root_8_8_9_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8988)
            · exact ok_root_8_8_9_b20_b24
            · exact ok_root_8_8_9_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9011)
            · exact ok_root_8_8_9_b20_b26
            · exact ok_root_8_8_9_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9045)
            · exact ok_root_8_8_9_b20_b28
            · exact ok_root_8_8_9_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9087)
            · exact ok_root_8_8_9_b20_b30
            · exact ok_root_8_8_9_b20_b31

private theorem ok_root_8_8_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.r T4_8.l T5_9.r suffix9101 = some suffix9110 := by decide +kernel

private theorem ok_root_8_8_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.r T4_8.r T5_9.l suffix9110 = some suffix9116 := by decide +kernel

private theorem ok_root_8_8_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.r T4_8.r T5_9.r suffix9116 = some suffix9117 := by decide +kernel

private theorem ok_root_8_8_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_11.r T3_8.l T4_8.l T5_9.l suffix9117 = some suffix9186 := by decide +kernel

private theorem ok_root_8_8_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_11.r T3_8.l T4_8.l T5_9.r suffix9186 = some suffix9190 := by decide +kernel

private theorem ok_root_8_8_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_11.r T3_8.l T4_8.r T5_9.l suffix9190 = some suffix9191 := by decide +kernel

private theorem ok_root_8_8_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_11.r T3_8.l T4_8.r T5_9.r suffix9191 = some suffix9192 := by decide +kernel

private theorem ok_root_8_8_9_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.l suffix9193 = some suffix9226 := by decide +kernel

private theorem ok_root_8_8_9_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.r suffix9226 = some suffix9257 := by decide +kernel

private theorem ok_root_8_8_9_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.l suffix9257 = some suffix9280 := by decide +kernel

private theorem ok_root_8_8_9_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.r suffix9280 = some suffix9301 := by decide +kernel

private theorem ok_root_8_8_9_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.l suffix9301 = some suffix9334 := by decide +kernel

private theorem ok_root_8_8_9_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.r suffix9334 = some suffix9367 := by decide +kernel

private theorem ok_root_8_8_9_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.l suffix9367 = some suffix9400 := by decide +kernel

private theorem ok_root_8_8_9_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.r suffix9400 = some suffix9433 := by decide +kernel

private theorem ok_root_8_8_9_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.l suffix9433 = some suffix9464 := by decide +kernel

private theorem ok_root_8_8_9_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.r suffix9464 = some suffix9485 := by decide +kernel

private theorem ok_root_8_8_9_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.l suffix9485 = some suffix9486 := by decide +kernel

private theorem ok_root_8_8_9_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.r suffix9486 = some suffix9487 := by decide +kernel

private theorem ok_root_8_8_9_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.l suffix9487 = some suffix9520 := by decide +kernel

private theorem ok_root_8_8_9_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.r suffix9520 = some suffix9553 := by decide +kernel

private theorem ok_root_8_8_9_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.l suffix9553 = some suffix9586 := by decide +kernel

private theorem ok_root_8_8_9_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.r suffix9586 = some suffix9618 := by decide +kernel

private theorem ok_root_8_8_9_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.l suffix9618 = some suffix9651 := by decide +kernel

private theorem ok_root_8_8_9_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.r suffix9651 = some suffix9684 := by decide +kernel

private theorem ok_root_8_8_9_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.l suffix9684 = some suffix9685 := by decide +kernel

private theorem ok_root_8_8_9_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.r suffix9685 = some suffix9708 := by decide +kernel

private theorem ok_root_8_8_9_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.l suffix9708 = some suffix9741 := by decide +kernel

private theorem ok_root_8_8_9_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.r suffix9741 = some suffix9774 := by decide +kernel

private theorem ok_root_8_8_9_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.l suffix9774 = some suffix9807 := by decide +kernel

private theorem ok_root_8_8_9_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.r suffix9807 = some suffix9840 := by decide +kernel

private theorem ok_root_8_8_9_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.l suffix9840 = some suffix9873 := by decide +kernel

private theorem ok_root_8_8_9_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.r suffix9873 = some suffix9906 := by decide +kernel

private theorem ok_root_8_8_9_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.l suffix9906 = some suffix9907 := by decide +kernel

private theorem ok_root_8_8_9_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.r suffix9907 = some suffix9908 := by decide +kernel

private theorem ok_root_8_8_9_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.l suffix9908 = some suffix9941 := by decide +kernel

private theorem ok_root_8_8_9_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.r suffix9941 = some suffix9974 := by decide +kernel

private theorem ok_root_8_8_9_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.l suffix9974 = some suffix10007 := by decide +kernel

private theorem ok_root_8_8_9_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.r suffix10007 = some suffix10040 := by decide +kernel

private theorem ok_root_8_8_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_11.r T3_8.r T4_8.l T5_9.l suffix9192 = some suffix10040 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_8.r T4_8.l T5_9.l suffix9193 = some suffix10040
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9618)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9433)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9226)
            · exact ok_root_8_8_9_b28_b0
            · exact ok_root_8_8_9_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9280)
            · exact ok_root_8_8_9_b28_b2
            · exact ok_root_8_8_9_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9334)
            · exact ok_root_8_8_9_b28_b4
            · exact ok_root_8_8_9_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9400)
            · exact ok_root_8_8_9_b28_b6
            · exact ok_root_8_8_9_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9487)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9464)
            · exact ok_root_8_8_9_b28_b8
            · exact ok_root_8_8_9_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9486)
            · exact ok_root_8_8_9_b28_b10
            · exact ok_root_8_8_9_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9520)
            · exact ok_root_8_8_9_b28_b12
            · exact ok_root_8_8_9_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9586)
            · exact ok_root_8_8_9_b28_b14
            · exact ok_root_8_8_9_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9840)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
            · exact ok_root_8_8_9_b28_b16
            · exact ok_root_8_8_9_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9685)
            · exact ok_root_8_8_9_b28_b18
            · exact ok_root_8_8_9_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9741)
            · exact ok_root_8_8_9_b28_b20
            · exact ok_root_8_8_9_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9807)
            · exact ok_root_8_8_9_b28_b22
            · exact ok_root_8_8_9_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9873)
            · exact ok_root_8_8_9_b28_b24
            · exact ok_root_8_8_9_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9907)
            · exact ok_root_8_8_9_b28_b26
            · exact ok_root_8_8_9_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9941)
            · exact ok_root_8_8_9_b28_b28
            · exact ok_root_8_8_9_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10007)
            · exact ok_root_8_8_9_b28_b30
            · exact ok_root_8_8_9_b28_b31

private theorem ok_root_8_8_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_11.r T3_8.r T4_8.l T5_9.r suffix10040 = some suffix10062 := by decide +kernel

private theorem ok_root_8_8_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_11.r T3_8.r T4_8.r T5_9.l suffix10062 = some suffix10080 := by decide +kernel

private theorem ok_root_8_8_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_11.r T3_8.r T4_8.r T5_9.r suffix10080 = some suffix10091 := by decide +kernel

private theorem ok_root_8_8_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_8.v).add T4_8.v).add T5_9.v) T1_4 T2_11 T3_8 T4_8 T5_9 suffix8304 = some suffix10091 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_11 T3_8 T4_8 T5_9 suffix8305 = some suffix10091
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8672)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8443)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8326)
            · exact ok_root_8_8_9_b0
            · exact ok_root_8_8_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
            · exact ok_root_8_8_9_b2
            · exact ok_root_8_8_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8440)
            · exact ok_root_8_8_9_b4
            · exact ok_root_8_8_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8442)
            · exact ok_root_8_8_9_b6
            · exact ok_root_8_8_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8449)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8448)
            · exact ok_root_8_8_9_b8
            · exact ok_root_8_8_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8449)
            · exact ok_root_8_8_9_b10
            · exact ok_root_8_8_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8658)
            · exact ok_root_8_8_9_b12
            · exact ok_root_8_8_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8670)
            · exact ok_root_8_8_9_b14
            · exact ok_root_8_8_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9117)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8745)
            · exact ok_root_8_8_9_b16
            · exact ok_root_8_8_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8749)
            · exact ok_root_8_8_9_b18
            · exact ok_root_8_8_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9101)
            · exact ok_root_8_8_9_b20
            · exact ok_root_8_8_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9116)
            · exact ok_root_8_8_9_b22
            · exact ok_root_8_8_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9192)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
            · exact ok_root_8_8_9_b24
            · exact ok_root_8_8_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9191)
            · exact ok_root_8_8_9_b26
            · exact ok_root_8_8_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10040)
            · exact ok_root_8_8_9_b28
            · exact ok_root_8_8_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10080)
            · exact ok_root_8_8_9_b30
            · exact ok_root_8_8_9_b31

private theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix10091 = some suffix10095 := by decide +kernel

private theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix10095 = some suffix10096 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix7674 = some suffix10096 := by
  have h12 : allH [] run_root_8_8 suffix10096 = some suffix10096 := rfl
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

private theorem ok_root_8_9 : run_root_8 T4_9 suffix10096 = some suffix10100 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix10100 = some suffix10100 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix10100 = some suffix10100 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix292 = some suffix10100 := by
  have h12 : allH [] run_root_8 suffix10100 = some suffix10100 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_11.v).add T3_9.v).add v.v) T1_4 T2_11 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix10100 = some suffix10103 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix10103 = some suffix10109 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix10109 = some suffix10129 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix10129 = some suffix10131 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix10131 = some suffix10131 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix10131 = some suffix10131 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix10131 = some suffix10133 := by decide +kernel

private noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_9.v).add T4_7.v).add v.v) T1_4 T2_11 T3_9 T4_7 v

private theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix10133 = some suffix10133 := by decide +kernel

private theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix10133 = some suffix10133 := by decide +kernel

private theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix10133 = some suffix10133 := by decide +kernel

private theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix10133 = some suffix10133 := by decide +kernel

private theorem ok_root_9_7_4 : run_root_9_7 T5_4 suffix10133 = some suffix10133 := by decide +kernel

private theorem ok_root_9_7_5 : run_root_9_7 T5_5 suffix10133 = some suffix10133 := by decide +kernel

private theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix10133 = some suffix10133 := by decide +kernel

private theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix10133 = some suffix10135 := by decide +kernel

private theorem ok_root_9_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.l T4_7.l T5_8.l suffix10136 = some suffix10136 := by decide +kernel

private theorem ok_root_9_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.l T4_7.l T5_8.r suffix10136 = some suffix10137 := by decide +kernel

private theorem ok_root_9_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.l T4_7.r T5_8.l suffix10137 = some suffix10138 := by decide +kernel

private theorem ok_root_9_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.l T4_7.r T5_8.r suffix10138 = some suffix10143 := by decide +kernel

private theorem ok_root_9_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.r T4_7.l T5_8.l suffix10143 = some suffix10143 := by decide +kernel

private theorem ok_root_9_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.r T4_7.l T5_8.r suffix10143 = some suffix10143 := by decide +kernel

private theorem ok_root_9_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.r T4_7.r T5_8.l suffix10143 = some suffix10143 := by decide +kernel

private theorem ok_root_9_7_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.r T4_7.r T5_8.r suffix10143 = some suffix10143 := by decide +kernel

private theorem ok_root_9_7_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.l T4_7.l T5_8.l suffix10143 = some suffix10144 := by decide +kernel

private theorem ok_root_9_7_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.l T4_7.l T5_8.r suffix10144 = some suffix10145 := by decide +kernel

private theorem ok_root_9_7_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.l T4_7.r T5_8.l suffix10145 = some suffix10146 := by decide +kernel

private theorem ok_root_9_7_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.l T4_7.r T5_8.r suffix10146 = some suffix10160 := by decide +kernel

private theorem ok_root_9_7_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.r T4_7.l T5_8.l suffix10160 = some suffix10160 := by decide +kernel

private theorem ok_root_9_7_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.r T4_7.l T5_8.r suffix10160 = some suffix10160 := by decide +kernel

private theorem ok_root_9_7_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.r T4_7.r T5_8.l suffix10160 = some suffix10160 := by decide +kernel

private theorem ok_root_9_7_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.r T4_7.r T5_8.r suffix10160 = some suffix10161 := by decide +kernel

private theorem ok_root_9_7_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.l T4_7.l T5_8.l suffix10161 = some suffix10162 := by decide +kernel

private theorem ok_root_9_7_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.l T4_7.l T5_8.r suffix10162 = some suffix10163 := by decide +kernel

private theorem ok_root_9_7_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.l T4_7.r T5_8.l suffix10163 = some suffix10164 := by decide +kernel

private theorem ok_root_9_7_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.l T4_7.r T5_8.r suffix10164 = some suffix10174 := by decide +kernel

private theorem ok_root_9_7_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.r T4_7.l T5_8.l suffix10174 = some suffix10174 := by decide +kernel

private theorem ok_root_9_7_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.r T4_7.l T5_8.r suffix10174 = some suffix10174 := by decide +kernel

private theorem ok_root_9_7_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.r T4_7.r T5_8.l suffix10174 = some suffix10174 := by decide +kernel

private theorem ok_root_9_7_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.r T4_7.r T5_8.r suffix10174 = some suffix10174 := by decide +kernel

private theorem ok_root_9_7_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.l T4_7.l T5_8.l suffix10174 = some suffix10179 := by decide +kernel

private theorem ok_root_9_7_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.l T4_7.l T5_8.r suffix10179 = some suffix10189 := by decide +kernel

private theorem ok_root_9_7_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.l T4_7.r T5_8.l suffix10189 = some suffix10203 := by decide +kernel

private theorem ok_root_9_7_8_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_7.r.l T5_8.r.l suffix10204 = some suffix10205 := by decide +kernel

private theorem ok_root_9_7_8_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_7.r.l T5_8.r.r suffix10205 = some suffix10206 := by decide +kernel

private theorem ok_root_9_7_8_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_7.r.r T5_8.r.l suffix10206 = some suffix10207 := by decide +kernel

private theorem ok_root_9_7_8_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_7.r.r T5_8.r.r suffix10207 = some suffix10240 := by decide +kernel

private theorem ok_root_9_7_8_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_7.r.l T5_8.r.l suffix10240 = some suffix10240 := by decide +kernel

private theorem ok_root_9_7_8_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_7.r.l T5_8.r.r suffix10240 = some suffix10241 := by decide +kernel

private theorem ok_root_9_7_8_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_7.r.r T5_8.r.l suffix10241 = some suffix10242 := by decide +kernel

private theorem ok_root_9_7_8_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_7.r.r T5_8.r.r suffix10242 = some suffix10243 := by decide +kernel

private theorem ok_root_9_7_8_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_7.r.l T5_8.r.l suffix10243 = some suffix10244 := by decide +kernel

private theorem ok_root_9_7_8_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_7.r.l T5_8.r.r suffix10244 = some suffix10245 := by decide +kernel

private theorem ok_root_9_7_8_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_7.r.r T5_8.r.l suffix10245 = some suffix10246 := by decide +kernel

private theorem ok_root_9_7_8_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_7.r.r T5_8.r.r suffix10246 = some suffix10279 := by decide +kernel

private theorem ok_root_9_7_8_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_7.r.l T5_8.r.l suffix10279 = some suffix10280 := by decide +kernel

private theorem ok_root_9_7_8_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_7.r.l T5_8.r.r suffix10280 = some suffix10281 := by decide +kernel

private theorem ok_root_9_7_8_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_7.r.r T5_8.r.l suffix10281 = some suffix10282 := by decide +kernel

private theorem ok_root_9_7_8_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_7.r.r T5_8.r.r suffix10282 = some suffix10283 := by decide +kernel

private theorem ok_root_9_7_8_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_7.r.l T5_8.r.l suffix10283 = some suffix10284 := by decide +kernel

private theorem ok_root_9_7_8_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_7.r.l T5_8.r.r suffix10284 = some suffix10285 := by decide +kernel

private theorem ok_root_9_7_8_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_7.r.r T5_8.r.l suffix10285 = some suffix10286 := by decide +kernel

private theorem ok_root_9_7_8_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_7.r.r T5_8.r.r suffix10286 = some suffix10319 := by decide +kernel

private theorem ok_root_9_7_8_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_7.r.l T5_8.r.l suffix10319 = some suffix10320 := by decide +kernel

private theorem ok_root_9_7_8_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_7.r.l T5_8.r.r suffix10320 = some suffix10321 := by decide +kernel

private theorem ok_root_9_7_8_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_7.r.r T5_8.r.l suffix10321 = some suffix10322 := by decide +kernel

private theorem ok_root_9_7_8_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_7.r.r T5_8.r.r suffix10322 = some suffix10323 := by decide +kernel

private theorem ok_root_9_7_8_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_7.r.l T5_8.r.l suffix10323 = some suffix10356 := by decide +kernel

private theorem ok_root_9_7_8_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_7.r.l T5_8.r.r suffix10356 = some suffix10389 := by decide +kernel

private theorem ok_root_9_7_8_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_7.r.r T5_8.r.l suffix10389 = some suffix10422 := by decide +kernel

private theorem ok_root_9_7_8_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_7.r.r T5_8.r.r suffix10422 = some suffix10455 := by decide +kernel

private theorem ok_root_9_7_8_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_7.r.l T5_8.r.l suffix10455 = some suffix10456 := by decide +kernel

private theorem ok_root_9_7_8_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_7.r.l T5_8.r.r suffix10456 = some suffix10457 := by decide +kernel

private theorem ok_root_9_7_8_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_7.r.r T5_8.r.l suffix10457 = some suffix10458 := by decide +kernel

private theorem ok_root_9_7_8_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_7.r.r T5_8.r.r suffix10458 = some suffix10490 := by decide +kernel

private theorem ok_root_9_7_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.l T4_7.r T5_8.r suffix10203 = some suffix10490 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_9.l T4_7.r T5_8.r suffix10204 = some suffix10490
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10283)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10243)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10240)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10205)
            · exact ok_root_9_7_8_b27_b0
            · exact ok_root_9_7_8_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
            · exact ok_root_9_7_8_b27_b2
            · exact ok_root_9_7_8_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10240)
            · exact ok_root_9_7_8_b27_b4
            · exact ok_root_9_7_8_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10242)
            · exact ok_root_9_7_8_b27_b6
            · exact ok_root_9_7_8_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10279)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10244)
            · exact ok_root_9_7_8_b27_b8
            · exact ok_root_9_7_8_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
            · exact ok_root_9_7_8_b27_b10
            · exact ok_root_9_7_8_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10280)
            · exact ok_root_9_7_8_b27_b12
            · exact ok_root_9_7_8_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10282)
            · exact ok_root_9_7_8_b27_b14
            · exact ok_root_9_7_8_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10323)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10284)
            · exact ok_root_9_7_8_b27_b16
            · exact ok_root_9_7_8_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10286)
            · exact ok_root_9_7_8_b27_b18
            · exact ok_root_9_7_8_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10320)
            · exact ok_root_9_7_8_b27_b20
            · exact ok_root_9_7_8_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10322)
            · exact ok_root_9_7_8_b27_b22
            · exact ok_root_9_7_8_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10455)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10356)
            · exact ok_root_9_7_8_b27_b24
            · exact ok_root_9_7_8_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
            · exact ok_root_9_7_8_b27_b26
            · exact ok_root_9_7_8_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10456)
            · exact ok_root_9_7_8_b27_b28
            · exact ok_root_9_7_8_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10458)
            · exact ok_root_9_7_8_b27_b30
            · exact ok_root_9_7_8_b27_b31

private theorem ok_root_9_7_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.r T4_7.l T5_8.l suffix10490 = some suffix10490 := by decide +kernel

private theorem ok_root_9_7_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.r T4_7.l T5_8.r suffix10490 = some suffix10490 := by decide +kernel

private theorem ok_root_9_7_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.r T4_7.r T5_8.l suffix10490 = some suffix10491 := by decide +kernel

private theorem ok_root_9_7_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.r T4_7.r T5_8.r suffix10491 = some suffix10492 := by decide +kernel

private theorem ok_root_9_7_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_9.v).add T4_7.v).add T5_8.v) T1_4 T2_11 T3_9 T4_7 T5_8 suffix10135 = some suffix10492 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_11 T3_9 T4_7 T5_8 suffix10136 = some suffix10492
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10161)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10136)
            · exact ok_root_9_7_8_b0
            · exact ok_root_9_7_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10138)
            · exact ok_root_9_7_8_b2
            · exact ok_root_9_7_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
            · exact ok_root_9_7_8_b4
            · exact ok_root_9_7_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
            · exact ok_root_9_7_8_b6
            · exact ok_root_9_7_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10160)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10144)
            · exact ok_root_9_7_8_b8
            · exact ok_root_9_7_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10146)
            · exact ok_root_9_7_8_b10
            · exact ok_root_9_7_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10160)
            · exact ok_root_9_7_8_b12
            · exact ok_root_9_7_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10160)
            · exact ok_root_9_7_8_b14
            · exact ok_root_9_7_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10162)
            · exact ok_root_9_7_8_b16
            · exact ok_root_9_7_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10164)
            · exact ok_root_9_7_8_b18
            · exact ok_root_9_7_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
            · exact ok_root_9_7_8_b20
            · exact ok_root_9_7_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
            · exact ok_root_9_7_8_b22
            · exact ok_root_9_7_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10490)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10179)
            · exact ok_root_9_7_8_b24
            · exact ok_root_9_7_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10203)
            · exact ok_root_9_7_8_b26
            · exact ok_root_9_7_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10490)
            · exact ok_root_9_7_8_b28
            · exact ok_root_9_7_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10491)
            · exact ok_root_9_7_8_b30
            · exact ok_root_9_7_8_b31

private theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix10492 = some suffix10707 := by decide +kernel

private theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix10707 = some suffix10708 := by decide +kernel

private theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix10708 = some suffix10708 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix10133 = some suffix10708 := by
  have h12 : allH [] run_root_9_7 suffix10708 = some suffix10708 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_9.v).add T4_8.v).add v.v) T1_4 T2_11 T3_9 T4_8 v

private theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix10708 = some suffix10709 := by decide +kernel

private theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix10709 = some suffix10710 := by decide +kernel

private theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix10710 = some suffix10710 := by decide +kernel

private theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix10710 = some suffix10710 := by decide +kernel

private theorem ok_root_9_8_4 : run_root_9_8 T5_4 suffix10710 = some suffix10710 := by decide +kernel

private theorem ok_root_9_8_5 : run_root_9_8 T5_5 suffix10710 = some suffix10710 := by decide +kernel

private theorem ok_root_9_8_6 : run_root_9_8 T5_6 suffix10710 = some suffix10710 := by decide +kernel

private theorem ok_root_9_8_7 : run_root_9_8 T5_7 suffix10710 = some suffix10711 := by decide +kernel

private theorem ok_root_9_8_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.l T4_8.l T5_8.l suffix10712 = some suffix10713 := by decide +kernel

private theorem ok_root_9_8_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.l T4_8.l T5_8.r suffix10713 = some suffix10717 := by decide +kernel

private theorem ok_root_9_8_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.l T4_8.r T5_8.l suffix10717 = some suffix10717 := by decide +kernel

private theorem ok_root_9_8_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.l T4_8.r T5_8.r suffix10717 = some suffix10718 := by decide +kernel

private theorem ok_root_9_8_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.r T4_8.l T5_8.l suffix10718 = some suffix10718 := by decide +kernel

private theorem ok_root_9_8_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.r T4_8.l T5_8.r suffix10718 = some suffix10718 := by decide +kernel

private theorem ok_root_9_8_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.r T4_8.r T5_8.l suffix10718 = some suffix10718 := by decide +kernel

private theorem ok_root_9_8_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.r T4_8.r T5_8.r suffix10718 = some suffix10718 := by decide +kernel

private theorem ok_root_9_8_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.l T4_8.l T5_8.l suffix10718 = some suffix10719 := by decide +kernel

private theorem ok_root_9_8_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.l T4_8.l T5_8.r suffix10719 = some suffix10735 := by decide +kernel

private theorem ok_root_9_8_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.l T4_8.r T5_8.l suffix10735 = some suffix10735 := by decide +kernel

private theorem ok_root_9_8_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.l T4_8.r T5_8.r suffix10735 = some suffix10736 := by decide +kernel

private theorem ok_root_9_8_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.r T4_8.l T5_8.l suffix10736 = some suffix10736 := by decide +kernel

private theorem ok_root_9_8_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.r T4_8.l T5_8.r suffix10736 = some suffix10737 := by decide +kernel

private theorem ok_root_9_8_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.r T4_8.r T5_8.l suffix10737 = some suffix10737 := by decide +kernel

private theorem ok_root_9_8_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.r T4_8.r T5_8.r suffix10737 = some suffix10738 := by decide +kernel

private theorem ok_root_9_8_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.l T4_8.l T5_8.l suffix10738 = some suffix10739 := by decide +kernel

private theorem ok_root_9_8_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.l T4_8.l T5_8.r suffix10739 = some suffix10753 := by decide +kernel

private theorem ok_root_9_8_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.l T4_8.r T5_8.l suffix10753 = some suffix10753 := by decide +kernel

private theorem ok_root_9_8_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.l T4_8.r T5_8.r suffix10753 = some suffix10754 := by decide +kernel

private theorem ok_root_9_8_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.r T4_8.l T5_8.l suffix10754 = some suffix10754 := by decide +kernel

private theorem ok_root_9_8_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.r T4_8.l T5_8.r suffix10754 = some suffix10755 := by decide +kernel

private theorem ok_root_9_8_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.r T4_8.r T5_8.l suffix10755 = some suffix10755 := by decide +kernel

private theorem ok_root_9_8_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.r T4_8.r T5_8.r suffix10755 = some suffix10755 := by decide +kernel

private theorem ok_root_9_8_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.l T4_8.l T5_8.l suffix10755 = some suffix10763 := by decide +kernel

private theorem ok_root_9_8_8_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.l T5_8.r.l suffix10764 = some suffix10765 := by decide +kernel

private theorem ok_root_9_8_8_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.l T5_8.r.r suffix10765 = some suffix10798 := by decide +kernel

private theorem ok_root_9_8_8_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.r T5_8.r.l suffix10798 = some suffix10799 := by decide +kernel

private theorem ok_root_9_8_8_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.r T5_8.r.r suffix10799 = some suffix10800 := by decide +kernel

private theorem ok_root_9_8_8_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.l T5_8.r.l suffix10800 = some suffix10801 := by decide +kernel

private theorem ok_root_9_8_8_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.l T5_8.r.r suffix10801 = some suffix10802 := by decide +kernel

private theorem ok_root_9_8_8_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.r T5_8.r.l suffix10802 = some suffix10803 := by decide +kernel

private theorem ok_root_9_8_8_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.r T5_8.r.r suffix10803 = some suffix10804 := by decide +kernel

private theorem ok_root_9_8_8_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.l T5_8.r.l suffix10804 = some suffix10805 := by decide +kernel

private theorem ok_root_9_8_8_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.l T5_8.r.r suffix10805 = some suffix10838 := by decide +kernel

private theorem ok_root_9_8_8_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.r T5_8.r.l suffix10838 = some suffix10839 := by decide +kernel

private theorem ok_root_9_8_8_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.r T5_8.r.r suffix10839 = some suffix10871 := by decide +kernel

private theorem ok_root_9_8_8_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.l T5_8.r.l suffix10871 = some suffix10872 := by decide +kernel

private theorem ok_root_9_8_8_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.l T5_8.r.r suffix10872 = some suffix10903 := by decide +kernel

private theorem ok_root_9_8_8_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.r T5_8.r.l suffix10903 = some suffix10904 := by decide +kernel

private theorem ok_root_9_8_8_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.r T5_8.r.r suffix10904 = some suffix10905 := by decide +kernel

private theorem ok_root_9_8_8_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.l T5_8.r.l suffix10905 = some suffix10906 := by decide +kernel

private theorem ok_root_9_8_8_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.l T5_8.r.r suffix10906 = some suffix10939 := by decide +kernel

private theorem ok_root_9_8_8_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.r T5_8.r.l suffix10939 = some suffix10940 := by decide +kernel

private theorem ok_root_9_8_8_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.r T5_8.r.r suffix10940 = some suffix10941 := by decide +kernel

private theorem ok_root_9_8_8_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.l T5_8.r.l suffix10941 = some suffix10942 := by decide +kernel

private theorem ok_root_9_8_8_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.l T5_8.r.r suffix10942 = some suffix10943 := by decide +kernel

private theorem ok_root_9_8_8_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.r T5_8.r.l suffix10943 = some suffix10944 := by decide +kernel

private theorem ok_root_9_8_8_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.r T5_8.r.r suffix10944 = some suffix10945 := by decide +kernel

private theorem ok_root_9_8_8_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.l T5_8.r.l suffix10945 = some suffix10978 := by decide +kernel

private theorem ok_root_9_8_8_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.l T5_8.r.r suffix10978 = some suffix11011 := by decide +kernel

private theorem ok_root_9_8_8_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.r T5_8.r.l suffix11011 = some suffix11012 := by decide +kernel

private theorem ok_root_9_8_8_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.r T5_8.r.r suffix11012 = some suffix11045 := by decide +kernel

private theorem ok_root_9_8_8_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.l T5_8.r.l suffix11045 = some suffix11046 := by decide +kernel

private theorem ok_root_9_8_8_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.l T5_8.r.r suffix11046 = some suffix11079 := by decide +kernel

private theorem ok_root_9_8_8_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.r T5_8.r.l suffix11079 = some suffix11080 := by decide +kernel

private theorem ok_root_9_8_8_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.r T5_8.r.r suffix11080 = some suffix11113 := by decide +kernel

private theorem ok_root_9_8_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.l T4_8.l T5_8.r suffix10763 = some suffix11113 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_9.l T4_8.l T5_8.r suffix10764 = some suffix11113
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10905)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10804)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10800)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10765)
            · exact ok_root_9_8_8_b25_b0
            · exact ok_root_9_8_8_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10799)
            · exact ok_root_9_8_8_b25_b2
            · exact ok_root_9_8_8_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10801)
            · exact ok_root_9_8_8_b25_b4
            · exact ok_root_9_8_8_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10803)
            · exact ok_root_9_8_8_b25_b6
            · exact ok_root_9_8_8_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10871)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10805)
            · exact ok_root_9_8_8_b25_b8
            · exact ok_root_9_8_8_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10839)
            · exact ok_root_9_8_8_b25_b10
            · exact ok_root_9_8_8_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10872)
            · exact ok_root_9_8_8_b25_b12
            · exact ok_root_9_8_8_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10904)
            · exact ok_root_9_8_8_b25_b14
            · exact ok_root_9_8_8_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10945)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10941)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10906)
            · exact ok_root_9_8_8_b25_b16
            · exact ok_root_9_8_8_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10940)
            · exact ok_root_9_8_8_b25_b18
            · exact ok_root_9_8_8_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10942)
            · exact ok_root_9_8_8_b25_b20
            · exact ok_root_9_8_8_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10944)
            · exact ok_root_9_8_8_b25_b22
            · exact ok_root_9_8_8_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10978)
            · exact ok_root_9_8_8_b25_b24
            · exact ok_root_9_8_8_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11012)
            · exact ok_root_9_8_8_b25_b26
            · exact ok_root_9_8_8_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11046)
            · exact ok_root_9_8_8_b25_b28
            · exact ok_root_9_8_8_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
            · exact ok_root_9_8_8_b25_b30
            · exact ok_root_9_8_8_b25_b31

private theorem ok_root_9_8_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.l T4_8.r T5_8.l suffix11113 = some suffix11114 := by decide +kernel

private theorem ok_root_9_8_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.l T4_8.r T5_8.r suffix11114 = some suffix11126 := by decide +kernel

private theorem ok_root_9_8_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.r T4_8.l T5_8.l suffix11126 = some suffix11127 := by decide +kernel

private theorem ok_root_9_8_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.r T4_8.l T5_8.r suffix11127 = some suffix11139 := by decide +kernel

private theorem ok_root_9_8_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.r T4_8.r T5_8.l suffix11139 = some suffix11139 := by decide +kernel

private theorem ok_root_9_8_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.r T4_8.r T5_8.r suffix11139 = some suffix11140 := by decide +kernel

private theorem ok_root_9_8_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_9.v).add T4_8.v).add T5_8.v) T1_4 T2_11 T3_9 T4_8 T5_8 suffix10711 = some suffix11140 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_11 T3_9 T4_8 T5_8 suffix10712 = some suffix11140
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10738)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10718)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10718)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10713)
            · exact ok_root_9_8_8_b0
            · exact ok_root_9_8_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10717)
            · exact ok_root_9_8_8_b2
            · exact ok_root_9_8_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10718)
            · exact ok_root_9_8_8_b4
            · exact ok_root_9_8_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10718)
            · exact ok_root_9_8_8_b6
            · exact ok_root_9_8_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10719)
            · exact ok_root_9_8_8_b8
            · exact ok_root_9_8_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10735)
            · exact ok_root_9_8_8_b10
            · exact ok_root_9_8_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10736)
            · exact ok_root_9_8_8_b12
            · exact ok_root_9_8_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10737)
            · exact ok_root_9_8_8_b14
            · exact ok_root_9_8_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10754)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10739)
            · exact ok_root_9_8_8_b16
            · exact ok_root_9_8_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10753)
            · exact ok_root_9_8_8_b18
            · exact ok_root_9_8_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10754)
            · exact ok_root_9_8_8_b20
            · exact ok_root_9_8_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10755)
            · exact ok_root_9_8_8_b22
            · exact ok_root_9_8_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10763)
            · exact ok_root_9_8_8_b24
            · exact ok_root_9_8_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11114)
            · exact ok_root_9_8_8_b26
            · exact ok_root_9_8_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11127)
            · exact ok_root_9_8_8_b28
            · exact ok_root_9_8_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11139)
            · exact ok_root_9_8_8_b30
            · exact ok_root_9_8_8_b31

private theorem ok_root_9_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_11.l T3_9.l T4_8.l T5_9.l suffix11141 = some suffix11147 := by decide +kernel

private theorem ok_root_9_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_11.l T3_9.l T4_8.l T5_9.r suffix11147 = some suffix11148 := by decide +kernel

private theorem ok_root_9_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_11.l T3_9.l T4_8.r T5_9.l suffix11148 = some suffix11149 := by decide +kernel

private theorem ok_root_9_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_11.l T3_9.l T4_8.r T5_9.r suffix11149 = some suffix11150 := by decide +kernel

private theorem ok_root_9_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_11.l T3_9.r T4_8.l T5_9.l suffix11150 = some suffix11150 := by decide +kernel

private theorem ok_root_9_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_11.l T3_9.r T4_8.l T5_9.r suffix11150 = some suffix11150 := by decide +kernel

private theorem ok_root_9_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_11.l T3_9.r T4_8.r T5_9.l suffix11150 = some suffix11150 := by decide +kernel

private theorem ok_root_9_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_11.l T3_9.r T4_8.r T5_9.r suffix11150 = some suffix11150 := by decide +kernel

private theorem ok_root_9_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_11.r T3_9.l T4_8.l T5_9.l suffix11150 = some suffix11274 := by decide +kernel

private theorem ok_root_9_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_11.r T3_9.l T4_8.l T5_9.r suffix11274 = some suffix11280 := by decide +kernel

private theorem ok_root_9_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_11.r T3_9.l T4_8.r T5_9.l suffix11280 = some suffix11289 := by decide +kernel

private theorem ok_root_9_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_11.r T3_9.l T4_8.r T5_9.r suffix11289 = some suffix11290 := by decide +kernel

private theorem ok_root_9_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_11.r T3_9.r T4_8.l T5_9.l suffix11290 = some suffix11291 := by decide +kernel

private theorem ok_root_9_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_11.r T3_9.r T4_8.l T5_9.r suffix11291 = some suffix11291 := by decide +kernel

private theorem ok_root_9_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_11.r T3_9.r T4_8.r T5_9.l suffix11291 = some suffix11292 := by decide +kernel

private theorem ok_root_9_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_11.r T3_9.r T4_8.r T5_9.r suffix11292 = some suffix11293 := by decide +kernel

private theorem ok_root_9_8_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_11.l T3_9.l T4_8.l T5_9.l suffix11293 = some suffix11417 := by decide +kernel

private theorem ok_root_9_8_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_11.l T3_9.l T4_8.l T5_9.r suffix11417 = some suffix11422 := by decide +kernel

private theorem ok_root_9_8_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_11.l T3_9.l T4_8.r T5_9.l suffix11422 = some suffix11431 := by decide +kernel

private theorem ok_root_9_8_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_11.l T3_9.l T4_8.r T5_9.r suffix11431 = some suffix11434 := by decide +kernel

private theorem ok_root_9_8_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_11.l T3_9.r T4_8.l T5_9.l suffix11434 = some suffix11435 := by decide +kernel

private theorem ok_root_9_8_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_11.l T3_9.r T4_8.l T5_9.r suffix11435 = some suffix11435 := by decide +kernel

private theorem ok_root_9_8_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_11.l T3_9.r T4_8.r T5_9.l suffix11435 = some suffix11436 := by decide +kernel

private theorem ok_root_9_8_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_11.l T3_9.r T4_8.r T5_9.r suffix11436 = some suffix11437 := by decide +kernel

private theorem ok_root_9_8_9_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.l suffix11438 = some suffix11471 := by decide +kernel

private theorem ok_root_9_8_9_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.r suffix11471 = some suffix11500 := by decide +kernel

private theorem ok_root_9_8_9_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.l suffix11500 = some suffix11533 := by decide +kernel

private theorem ok_root_9_8_9_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.r suffix11533 = some suffix11566 := by decide +kernel

private theorem ok_root_9_8_9_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.l suffix11566 = some suffix11587 := by decide +kernel

private theorem ok_root_9_8_9_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.r suffix11587 = some suffix11592 := by decide +kernel

private theorem ok_root_9_8_9_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.l suffix11592 = some suffix11615 := by decide +kernel

private theorem ok_root_9_8_9_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.r suffix11615 = some suffix11632 := by decide +kernel

private theorem ok_root_9_8_9_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.l suffix11632 = some suffix11665 := by decide +kernel

private theorem ok_root_9_8_9_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.r suffix11665 = some suffix11696 := by decide +kernel

private theorem ok_root_9_8_9_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.l suffix11696 = some suffix11729 := by decide +kernel

private theorem ok_root_9_8_9_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.r suffix11729 = some suffix11762 := by decide +kernel

private theorem ok_root_9_8_9_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.l suffix11762 = some suffix11793 := by decide +kernel

private theorem ok_root_9_8_9_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.r suffix11793 = some suffix11804 := by decide +kernel

private theorem ok_root_9_8_9_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.l suffix11804 = some suffix11837 := by decide +kernel

private theorem ok_root_9_8_9_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.r suffix11837 = some suffix11868 := by decide +kernel

private theorem ok_root_9_8_9_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.l suffix11868 = some suffix11901 := by decide +kernel

private theorem ok_root_9_8_9_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.r suffix11901 = some suffix11934 := by decide +kernel

private theorem ok_root_9_8_9_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.l suffix11934 = some suffix11967 := by decide +kernel

private theorem ok_root_9_8_9_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.r suffix11967 = some suffix12000 := by decide +kernel

private theorem ok_root_9_8_9_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.l suffix12000 = some suffix12025 := by decide +kernel

private theorem ok_root_9_8_9_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.r suffix12025 = some suffix12026 := by decide +kernel

private theorem ok_root_9_8_9_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.l suffix12026 = some suffix12051 := by decide +kernel

private theorem ok_root_9_8_9_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.r suffix12051 = some suffix12076 := by decide +kernel

private theorem ok_root_9_8_9_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.l suffix12076 = some suffix12109 := by decide +kernel

private theorem ok_root_9_8_9_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.r suffix12109 = some suffix12142 := by decide +kernel

private theorem ok_root_9_8_9_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.l suffix12142 = some suffix12175 := by decide +kernel

private theorem ok_root_9_8_9_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.r suffix12175 = some suffix12208 := by decide +kernel

private theorem ok_root_9_8_9_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.l suffix12208 = some suffix12241 := by decide +kernel

private theorem ok_root_9_8_9_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.r suffix12241 = some suffix12270 := by decide +kernel

private theorem ok_root_9_8_9_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.l suffix12270 = some suffix12303 := by decide +kernel

private theorem ok_root_9_8_9_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.r suffix12303 = some suffix12336 := by decide +kernel

private theorem ok_root_9_8_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_11.r T3_9.l T4_8.l T5_9.l suffix11437 = some suffix12336 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_9.l T4_8.l T5_9.l suffix11438 = some suffix12336
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11868)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11632)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11566)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11471)
            · exact ok_root_9_8_9_b24_b0
            · exact ok_root_9_8_9_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11533)
            · exact ok_root_9_8_9_b24_b2
            · exact ok_root_9_8_9_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11587)
            · exact ok_root_9_8_9_b24_b4
            · exact ok_root_9_8_9_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11615)
            · exact ok_root_9_8_9_b24_b6
            · exact ok_root_9_8_9_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11762)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11665)
            · exact ok_root_9_8_9_b24_b8
            · exact ok_root_9_8_9_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11729)
            · exact ok_root_9_8_9_b24_b10
            · exact ok_root_9_8_9_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11793)
            · exact ok_root_9_8_9_b24_b12
            · exact ok_root_9_8_9_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11837)
            · exact ok_root_9_8_9_b24_b14
            · exact ok_root_9_8_9_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12076)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11901)
            · exact ok_root_9_8_9_b24_b16
            · exact ok_root_9_8_9_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11967)
            · exact ok_root_9_8_9_b24_b18
            · exact ok_root_9_8_9_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12025)
            · exact ok_root_9_8_9_b24_b20
            · exact ok_root_9_8_9_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12051)
            · exact ok_root_9_8_9_b24_b22
            · exact ok_root_9_8_9_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12208)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12109)
            · exact ok_root_9_8_9_b24_b24
            · exact ok_root_9_8_9_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12175)
            · exact ok_root_9_8_9_b24_b26
            · exact ok_root_9_8_9_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12241)
            · exact ok_root_9_8_9_b24_b28
            · exact ok_root_9_8_9_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12303)
            · exact ok_root_9_8_9_b24_b30
            · exact ok_root_9_8_9_b24_b31

private theorem ok_root_9_8_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_11.r T3_9.l T4_8.l T5_9.r suffix12336 = some suffix12413 := by decide +kernel

private theorem ok_root_9_8_9_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.r.l T5_9.l.l suffix12414 = some suffix12415 := by decide +kernel

private theorem ok_root_9_8_9_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.r.l T5_9.l.r suffix12415 = some suffix12434 := by decide +kernel

private theorem ok_root_9_8_9_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.r.r T5_9.l.l suffix12434 = some suffix12434 := by decide +kernel

private theorem ok_root_9_8_9_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.r.r T5_9.l.r suffix12434 = some suffix12435 := by decide +kernel

private theorem ok_root_9_8_9_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.r.l T5_9.l.l suffix12435 = some suffix12436 := by decide +kernel

private theorem ok_root_9_8_9_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.r.l T5_9.l.r suffix12436 = some suffix12437 := by decide +kernel

private theorem ok_root_9_8_9_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.r.r T5_9.l.l suffix12437 = some suffix12437 := by decide +kernel

private theorem ok_root_9_8_9_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.r.r T5_9.l.r suffix12437 = some suffix12438 := by decide +kernel

private theorem ok_root_9_8_9_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.r.l T5_9.l.l suffix12438 = some suffix12461 := by decide +kernel

private theorem ok_root_9_8_9_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.r.l T5_9.l.r suffix12461 = some suffix12488 := by decide +kernel

private theorem ok_root_9_8_9_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.r.r T5_9.l.l suffix12488 = some suffix12489 := by decide +kernel

private theorem ok_root_9_8_9_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.r.r T5_9.l.r suffix12489 = some suffix12490 := by decide +kernel

private theorem ok_root_9_8_9_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.r.l T5_9.l.l suffix12490 = some suffix12514 := by decide +kernel

private theorem ok_root_9_8_9_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.r.l T5_9.l.r suffix12514 = some suffix12543 := by decide +kernel

private theorem ok_root_9_8_9_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.r.r T5_9.l.l suffix12543 = some suffix12544 := by decide +kernel

private theorem ok_root_9_8_9_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.r.r T5_9.l.r suffix12544 = some suffix12545 := by decide +kernel

private theorem ok_root_9_8_9_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.r.l T5_9.l.l suffix12545 = some suffix12546 := by decide +kernel

private theorem ok_root_9_8_9_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.r.l T5_9.l.r suffix12546 = some suffix12571 := by decide +kernel

private theorem ok_root_9_8_9_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.r.r T5_9.l.l suffix12571 = some suffix12572 := by decide +kernel

private theorem ok_root_9_8_9_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.r.r T5_9.l.r suffix12572 = some suffix12573 := by decide +kernel

private theorem ok_root_9_8_9_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.r.l T5_9.l.l suffix12573 = some suffix12574 := by decide +kernel

private theorem ok_root_9_8_9_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.r.l T5_9.l.r suffix12574 = some suffix12591 := by decide +kernel

private theorem ok_root_9_8_9_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.r.r T5_9.l.l suffix12591 = some suffix12592 := by decide +kernel

private theorem ok_root_9_8_9_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.r.r T5_9.l.r suffix12592 = some suffix12593 := by decide +kernel

private theorem ok_root_9_8_9_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.r.l T5_9.l.l suffix12593 = some suffix12626 := by decide +kernel

private theorem ok_root_9_8_9_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.r.l T5_9.l.r suffix12626 = some suffix12659 := by decide +kernel

private theorem ok_root_9_8_9_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.r.r T5_9.l.l suffix12659 = some suffix12660 := by decide +kernel

private theorem ok_root_9_8_9_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.r.r T5_9.l.r suffix12660 = some suffix12661 := by decide +kernel

private theorem ok_root_9_8_9_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.r.l T5_9.l.l suffix12661 = some suffix12694 := by decide +kernel

private theorem ok_root_9_8_9_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.r.l T5_9.l.r suffix12694 = some suffix12727 := by decide +kernel

private theorem ok_root_9_8_9_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.r.r T5_9.l.l suffix12727 = some suffix12728 := by decide +kernel

private theorem ok_root_9_8_9_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.r.r T5_9.l.r suffix12728 = some suffix12729 := by decide +kernel

private theorem ok_root_9_8_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_11.r T3_9.l T4_8.r T5_9.l suffix12413 = some suffix12729 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_9.l T4_8.r T5_9.l suffix12414 = some suffix12729
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12545)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12438)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12435)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12415)
            · exact ok_root_9_8_9_b26_b0
            · exact ok_root_9_8_9_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12434)
            · exact ok_root_9_8_9_b26_b2
            · exact ok_root_9_8_9_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12436)
            · exact ok_root_9_8_9_b26_b4
            · exact ok_root_9_8_9_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12437)
            · exact ok_root_9_8_9_b26_b6
            · exact ok_root_9_8_9_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12490)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12461)
            · exact ok_root_9_8_9_b26_b8
            · exact ok_root_9_8_9_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12489)
            · exact ok_root_9_8_9_b26_b10
            · exact ok_root_9_8_9_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
            · exact ok_root_9_8_9_b26_b12
            · exact ok_root_9_8_9_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12544)
            · exact ok_root_9_8_9_b26_b14
            · exact ok_root_9_8_9_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12593)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12573)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12546)
            · exact ok_root_9_8_9_b26_b16
            · exact ok_root_9_8_9_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12572)
            · exact ok_root_9_8_9_b26_b18
            · exact ok_root_9_8_9_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12574)
            · exact ok_root_9_8_9_b26_b20
            · exact ok_root_9_8_9_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12592)
            · exact ok_root_9_8_9_b26_b22
            · exact ok_root_9_8_9_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12661)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12626)
            · exact ok_root_9_8_9_b26_b24
            · exact ok_root_9_8_9_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12660)
            · exact ok_root_9_8_9_b26_b26
            · exact ok_root_9_8_9_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12694)
            · exact ok_root_9_8_9_b26_b28
            · exact ok_root_9_8_9_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12728)
            · exact ok_root_9_8_9_b26_b30
            · exact ok_root_9_8_9_b26_b31

private theorem ok_root_9_8_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_11.r T3_9.l T4_8.r T5_9.r suffix12729 = some suffix12814 := by decide +kernel

private theorem ok_root_9_8_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_11.r T3_9.r T4_8.l T5_9.l suffix12814 = some suffix12851 := by decide +kernel

private theorem ok_root_9_8_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_11.r T3_9.r T4_8.l T5_9.r suffix12851 = some suffix12853 := by decide +kernel

private theorem ok_root_9_8_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_11.r T3_9.r T4_8.r T5_9.l suffix12853 = some suffix12895 := by decide +kernel

private theorem ok_root_9_8_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_11.r T3_9.r T4_8.r T5_9.r suffix12895 = some suffix12906 := by decide +kernel

private theorem ok_root_9_8_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_9.v).add T4_8.v).add T5_9.v) T1_4 T2_11 T3_9 T4_8 T5_9 suffix11140 = some suffix12906 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_11 T3_9 T4_8 T5_9 suffix11141 = some suffix12906
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11293)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11150)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11147)
            · exact ok_root_9_8_9_b0
            · exact ok_root_9_8_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11149)
            · exact ok_root_9_8_9_b2
            · exact ok_root_9_8_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11150)
            · exact ok_root_9_8_9_b4
            · exact ok_root_9_8_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11150)
            · exact ok_root_9_8_9_b6
            · exact ok_root_9_8_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11290)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11274)
            · exact ok_root_9_8_9_b8
            · exact ok_root_9_8_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11289)
            · exact ok_root_9_8_9_b10
            · exact ok_root_9_8_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11291)
            · exact ok_root_9_8_9_b12
            · exact ok_root_9_8_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11292)
            · exact ok_root_9_8_9_b14
            · exact ok_root_9_8_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11437)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11417)
            · exact ok_root_9_8_9_b16
            · exact ok_root_9_8_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11431)
            · exact ok_root_9_8_9_b18
            · exact ok_root_9_8_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11435)
            · exact ok_root_9_8_9_b20
            · exact ok_root_9_8_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11436)
            · exact ok_root_9_8_9_b22
            · exact ok_root_9_8_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12814)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12336)
            · exact ok_root_9_8_9_b24
            · exact ok_root_9_8_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12729)
            · exact ok_root_9_8_9_b26
            · exact ok_root_9_8_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12851)
            · exact ok_root_9_8_9_b28
            · exact ok_root_9_8_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12895)
            · exact ok_root_9_8_9_b30
            · exact ok_root_9_8_9_b31

private theorem ok_root_9_8_10 : run_root_9_8 T5_10 suffix12906 = some suffix12912 := by decide +kernel

private theorem ok_root_9_8_11 : run_root_9_8 T5_11 suffix12912 = some suffix12913 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix10708 = some suffix12913 := by
  have h12 : allH [] run_root_9_8 suffix12913 = some suffix12913 := rfl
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

private theorem ok_root_9_9 : run_root_9 T4_9 suffix12913 = some suffix12929 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix12929 = some suffix12931 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix12931 = some suffix12933 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix10100 = some suffix12933 := by
  have h12 : allH [] run_root_9 suffix12933 = some suffix12933 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix12933 = some suffix12987 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12987 = some suffix13007 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_11.v) T1_4 T2_11 L3 L4 L5 suffix0 = some suffix13007 := by
  have h12 : allH [] run_root suffix13007 = some suffix13007 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_11

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_4_11 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_11 L3 L4 L5 hs_4_11 = true := by
  rw [Replay04_11.original]
  exact Replay04_11.checked
#print axioms sub2_4_11
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_4_11 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
