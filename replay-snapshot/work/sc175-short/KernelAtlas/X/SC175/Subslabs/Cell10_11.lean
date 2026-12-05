import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell10_11
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_11.v).add v.v) T1_10 T2_11 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix6 = some suffix219 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_11.v).add T3_2.v).add v.v) T1_10 T2_11 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix219 = some suffix219 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix219 = some suffix219 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix219 = some suffix221 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix221 = some suffix221 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix221 = some suffix221 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix221 = some suffix223 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix223 = some suffix309 := by decide +kernel

private noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_2.v).add T4_7.v).add v.v) T1_10 T2_11 T3_2 T4_7 v

private theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix309 = some suffix309 := by decide +kernel

private theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix309 = some suffix322 := by decide +kernel

private theorem ok_root_2_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.l T4_7.l T5_2.l suffix323 = some suffix324 := by decide +kernel

private theorem ok_root_2_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.l T4_7.l T5_2.r suffix324 = some suffix384 := by decide +kernel

private theorem ok_root_2_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.l T4_7.r T5_2.l suffix384 = some suffix385 := by decide +kernel

private theorem ok_root_2_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.l T4_7.r T5_2.r suffix385 = some suffix578 := by decide +kernel

private theorem ok_root_2_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.r T4_7.l T5_2.l suffix578 = some suffix579 := by decide +kernel

private theorem ok_root_2_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.r T4_7.l T5_2.r suffix579 = some suffix595 := by decide +kernel

private theorem ok_root_2_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.r T4_7.r T5_2.l suffix595 = some suffix596 := by decide +kernel

private theorem ok_root_2_7_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.r T4_7.r T5_2.r suffix596 = some suffix753 := by decide +kernel

private theorem ok_root_2_7_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.l T4_7.l T5_2.l suffix753 = some suffix754 := by decide +kernel

private theorem ok_root_2_7_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.l T4_7.l T5_2.r suffix754 = some suffix771 := by decide +kernel

private theorem ok_root_2_7_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.l T4_7.r T5_2.l suffix771 = some suffix772 := by decide +kernel

private theorem ok_root_2_7_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.l T4_7.r T5_2.r suffix772 = some suffix789 := by decide +kernel

private theorem ok_root_2_7_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.r T4_7.l T5_2.l suffix789 = some suffix790 := by decide +kernel

private theorem ok_root_2_7_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.r T4_7.l T5_2.r suffix790 = some suffix809 := by decide +kernel

private theorem ok_root_2_7_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.r T4_7.r T5_2.l suffix809 = some suffix810 := by decide +kernel

private theorem ok_root_2_7_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.r T4_7.r T5_2.r suffix810 = some suffix906 := by decide +kernel

private theorem ok_root_2_7_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_2.l T4_7.l T5_2.l suffix906 = some suffix939 := by decide +kernel

private theorem ok_root_2_7_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.l.l T5_2.r.l suffix940 = some suffix964 := by decide +kernel

private theorem ok_root_2_7_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.l.l T5_2.r.r suffix964 = some suffix965 := by decide +kernel

private theorem ok_root_2_7_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.l.r T5_2.r.l suffix965 = some suffix998 := by decide +kernel

private theorem ok_root_2_7_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.l.r T5_2.r.r suffix998 = some suffix1030 := by decide +kernel

private theorem ok_root_2_7_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.l.l T5_2.r.l suffix1030 = some suffix1031 := by decide +kernel

private theorem ok_root_2_7_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.l.l T5_2.r.r suffix1031 = some suffix1032 := by decide +kernel

private theorem ok_root_2_7_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.l.r T5_2.r.l suffix1032 = some suffix1062 := by decide +kernel

private theorem ok_root_2_7_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.l.r T5_2.r.r suffix1062 = some suffix1088 := by decide +kernel

private theorem ok_root_2_7_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.l.l T5_2.r.l suffix1088 = some suffix1121 := by decide +kernel

private theorem ok_root_2_7_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.l.l T5_2.r.r suffix1121 = some suffix1122 := by decide +kernel

private theorem ok_root_2_7_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.l.r T5_2.r.l suffix1122 = some suffix1155 := by decide +kernel

private theorem ok_root_2_7_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.l.r T5_2.r.r suffix1155 = some suffix1188 := by decide +kernel

private theorem ok_root_2_7_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.l.l T5_2.r.l suffix1188 = some suffix1218 := by decide +kernel

private theorem ok_root_2_7_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.l.l T5_2.r.r suffix1218 = some suffix1219 := by decide +kernel

private theorem ok_root_2_7_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.l.r T5_2.r.l suffix1219 = some suffix1252 := by decide +kernel

private theorem ok_root_2_7_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.l.r T5_2.r.r suffix1252 = some suffix1285 := by decide +kernel

private theorem ok_root_2_7_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.l.l T5_2.r.l suffix1285 = some suffix1286 := by decide +kernel

private theorem ok_root_2_7_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.l.l T5_2.r.r suffix1286 = some suffix1287 := by decide +kernel

private theorem ok_root_2_7_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.l.r T5_2.r.l suffix1287 = some suffix1288 := by decide +kernel

private theorem ok_root_2_7_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.l.r T5_2.r.r suffix1288 = some suffix1302 := by decide +kernel

private theorem ok_root_2_7_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.l.l T5_2.r.l suffix1302 = some suffix1303 := by decide +kernel

private theorem ok_root_2_7_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.l.l T5_2.r.r suffix1303 = some suffix1304 := by decide +kernel

private theorem ok_root_2_7_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.l.r T5_2.r.l suffix1304 = some suffix1305 := by decide +kernel

private theorem ok_root_2_7_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.l.r T5_2.r.r suffix1305 = some suffix1319 := by decide +kernel

private theorem ok_root_2_7_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.l.l T5_2.r.l suffix1319 = some suffix1351 := by decide +kernel

private theorem ok_root_2_7_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.l.l T5_2.r.r suffix1351 = some suffix1365 := by decide +kernel

private theorem ok_root_2_7_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.l.r T5_2.r.l suffix1365 = some suffix1398 := by decide +kernel

private theorem ok_root_2_7_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.l.r T5_2.r.r suffix1398 = some suffix1430 := by decide +kernel

private theorem ok_root_2_7_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.l.l T5_2.r.l suffix1430 = some suffix1456 := by decide +kernel

private theorem ok_root_2_7_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.l.l T5_2.r.r suffix1456 = some suffix1470 := by decide +kernel

private theorem ok_root_2_7_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.l.r T5_2.r.l suffix1470 = some suffix1503 := by decide +kernel

private theorem ok_root_2_7_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.l.r T5_2.r.r suffix1503 = some suffix1536 := by decide +kernel

private theorem ok_root_2_7_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_2.l T4_7.l T5_2.r suffix939 = some suffix1536 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.l T3_2.l T4_7.l T5_2.r suffix940 = some suffix1536
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1088)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
            · exact ok_root_2_7_2_b17_b0
            · exact ok_root_2_7_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
            · exact ok_root_2_7_2_b17_b2
            · exact ok_root_2_7_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
            · exact ok_root_2_7_2_b17_b4
            · exact ok_root_2_7_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1062)
            · exact ok_root_2_7_2_b17_b6
            · exact ok_root_2_7_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1121)
            · exact ok_root_2_7_2_b17_b8
            · exact ok_root_2_7_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
            · exact ok_root_2_7_2_b17_b10
            · exact ok_root_2_7_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1218)
            · exact ok_root_2_7_2_b17_b12
            · exact ok_root_2_7_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1252)
            · exact ok_root_2_7_2_b17_b14
            · exact ok_root_2_7_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
            · exact ok_root_2_7_2_b17_b16
            · exact ok_root_2_7_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
            · exact ok_root_2_7_2_b17_b18
            · exact ok_root_2_7_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1303)
            · exact ok_root_2_7_2_b17_b20
            · exact ok_root_2_7_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1305)
            · exact ok_root_2_7_2_b17_b22
            · exact ok_root_2_7_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
            · exact ok_root_2_7_2_b17_b24
            · exact ok_root_2_7_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
            · exact ok_root_2_7_2_b17_b26
            · exact ok_root_2_7_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1456)
            · exact ok_root_2_7_2_b17_b28
            · exact ok_root_2_7_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
            · exact ok_root_2_7_2_b17_b30
            · exact ok_root_2_7_2_b17_b31

private theorem ok_root_2_7_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_2.l T4_7.r T5_2.l suffix1536 = some suffix1553 := by decide +kernel

private theorem ok_root_2_7_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.l T5_2.r.l suffix1554 = some suffix1572 := by decide +kernel

private theorem ok_root_2_7_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.l T5_2.r.r suffix1572 = some suffix1600 := by decide +kernel

private theorem ok_root_2_7_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.r T5_2.r.l suffix1600 = some suffix1601 := by decide +kernel

private theorem ok_root_2_7_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.r T5_2.r.r suffix1601 = some suffix1607 := by decide +kernel

private theorem ok_root_2_7_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.l T5_2.r.l suffix1607 = some suffix1608 := by decide +kernel

private theorem ok_root_2_7_2_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.l T5_2.r.r suffix1608 = some suffix1641 := by decide +kernel

private theorem ok_root_2_7_2_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.r T5_2.r.l suffix1641 = some suffix1642 := by decide +kernel

private theorem ok_root_2_7_2_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.r T5_2.r.r suffix1642 = some suffix1662 := by decide +kernel

private theorem ok_root_2_7_2_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.l T5_2.r.l suffix1662 = some suffix1692 := by decide +kernel

private theorem ok_root_2_7_2_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.l T5_2.r.r suffix1692 = some suffix1725 := by decide +kernel

private theorem ok_root_2_7_2_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.r T5_2.r.l suffix1725 = some suffix1726 := by decide +kernel

private theorem ok_root_2_7_2_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.r T5_2.r.r suffix1726 = some suffix1748 := by decide +kernel

private theorem ok_root_2_7_2_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.l T5_2.r.l suffix1748 = some suffix1781 := by decide +kernel

private theorem ok_root_2_7_2_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.l T5_2.r.r suffix1781 = some suffix1814 := by decide +kernel

private theorem ok_root_2_7_2_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.r T5_2.r.l suffix1814 = some suffix1815 := by decide +kernel

private theorem ok_root_2_7_2_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.r T5_2.r.r suffix1815 = some suffix1848 := by decide +kernel

private theorem ok_root_2_7_2_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.l T5_2.r.l suffix1848 = some suffix1849 := by decide +kernel

private theorem ok_root_2_7_2_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.l T5_2.r.r suffix1849 = some suffix1859 := by decide +kernel

private theorem ok_root_2_7_2_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.r T5_2.r.l suffix1859 = some suffix1860 := by decide +kernel

private theorem ok_root_2_7_2_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.r T5_2.r.r suffix1860 = some suffix1861 := by decide +kernel

private theorem ok_root_2_7_2_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.l T5_2.r.l suffix1861 = some suffix1862 := by decide +kernel

private theorem ok_root_2_7_2_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.l T5_2.r.r suffix1862 = some suffix1887 := by decide +kernel

private theorem ok_root_2_7_2_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.r T5_2.r.l suffix1887 = some suffix1888 := by decide +kernel

private theorem ok_root_2_7_2_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.r T5_2.r.r suffix1888 = some suffix1900 := by decide +kernel

private theorem ok_root_2_7_2_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.l T5_2.r.l suffix1900 = some suffix1926 := by decide +kernel

private theorem ok_root_2_7_2_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.l T5_2.r.r suffix1926 = some suffix1957 := by decide +kernel

private theorem ok_root_2_7_2_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.r T5_2.r.l suffix1957 = some suffix1958 := by decide +kernel

private theorem ok_root_2_7_2_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.r T5_2.r.r suffix1958 = some suffix1969 := by decide +kernel

private theorem ok_root_2_7_2_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.l T5_2.r.l suffix1969 = some suffix2002 := by decide +kernel

private theorem ok_root_2_7_2_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.l T5_2.r.r suffix2002 = some suffix2035 := by decide +kernel

private theorem ok_root_2_7_2_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.r T5_2.r.l suffix2035 = some suffix2036 := by decide +kernel

private theorem ok_root_2_7_2_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.r T5_2.r.r suffix2036 = some suffix2069 := by decide +kernel

private theorem ok_root_2_7_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_2.l T4_7.r T5_2.r suffix1553 = some suffix2069 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.l T3_2.l T4_7.r T5_2.r suffix1554 = some suffix2069
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1848)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
            · exact ok_root_2_7_2_b19_b0
            · exact ok_root_2_7_2_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1601)
            · exact ok_root_2_7_2_b19_b2
            · exact ok_root_2_7_2_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1608)
            · exact ok_root_2_7_2_b19_b4
            · exact ok_root_2_7_2_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1642)
            · exact ok_root_2_7_2_b19_b6
            · exact ok_root_2_7_2_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1748)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
            · exact ok_root_2_7_2_b19_b8
            · exact ok_root_2_7_2_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1726)
            · exact ok_root_2_7_2_b19_b10
            · exact ok_root_2_7_2_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1781)
            · exact ok_root_2_7_2_b19_b12
            · exact ok_root_2_7_2_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1815)
            · exact ok_root_2_7_2_b19_b14
            · exact ok_root_2_7_2_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1861)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1849)
            · exact ok_root_2_7_2_b19_b16
            · exact ok_root_2_7_2_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1860)
            · exact ok_root_2_7_2_b19_b18
            · exact ok_root_2_7_2_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1862)
            · exact ok_root_2_7_2_b19_b20
            · exact ok_root_2_7_2_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1888)
            · exact ok_root_2_7_2_b19_b22
            · exact ok_root_2_7_2_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
            · exact ok_root_2_7_2_b19_b24
            · exact ok_root_2_7_2_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1958)
            · exact ok_root_2_7_2_b19_b26
            · exact ok_root_2_7_2_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2002)
            · exact ok_root_2_7_2_b19_b28
            · exact ok_root_2_7_2_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2036)
            · exact ok_root_2_7_2_b19_b30
            · exact ok_root_2_7_2_b19_b31

private theorem ok_root_2_7_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_2.r T4_7.l T5_2.l suffix2069 = some suffix2085 := by decide +kernel

private theorem ok_root_2_7_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_2.r T4_7.l T5_2.r suffix2085 = some suffix2190 := by decide +kernel

private theorem ok_root_2_7_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_2.r T4_7.r T5_2.l suffix2190 = some suffix2209 := by decide +kernel

private theorem ok_root_2_7_2_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_7.r.l T5_2.r.l suffix2210 = some suffix2211 := by decide +kernel

private theorem ok_root_2_7_2_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_7.r.l T5_2.r.r suffix2211 = some suffix2238 := by decide +kernel

private theorem ok_root_2_7_2_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_7.r.r T5_2.r.l suffix2238 = some suffix2239 := by decide +kernel

private theorem ok_root_2_7_2_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_7.r.r T5_2.r.r suffix2239 = some suffix2265 := by decide +kernel

private theorem ok_root_2_7_2_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.r.r T4_7.r.l T5_2.r.l suffix2265 = some suffix2266 := by decide +kernel

private theorem ok_root_2_7_2_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.r.r T4_7.r.l T5_2.r.r suffix2266 = some suffix2267 := by decide +kernel

private theorem ok_root_2_7_2_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.l T3_2.r.r T4_7.r.r T5_2.r.l suffix2267 = some suffix2268 := by decide +kernel

private theorem ok_root_2_7_2_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.l T3_2.r.r T4_7.r.r T5_2.r.r suffix2268 = some suffix2269 := by decide +kernel

private theorem ok_root_2_7_2_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.r.l T4_7.r.l T5_2.r.l suffix2269 = some suffix2302 := by decide +kernel

private theorem ok_root_2_7_2_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.r.l T4_7.r.l T5_2.r.r suffix2302 = some suffix2335 := by decide +kernel

private theorem ok_root_2_7_2_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.r.l T4_7.r.r T5_2.r.l suffix2335 = some suffix2336 := by decide +kernel

private theorem ok_root_2_7_2_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.r.l T4_7.r.r T5_2.r.r suffix2336 = some suffix2369 := by decide +kernel

private theorem ok_root_2_7_2_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.r.r T4_7.r.l T5_2.r.l suffix2369 = some suffix2370 := by decide +kernel

private theorem ok_root_2_7_2_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.r.r T4_7.r.l T5_2.r.r suffix2370 = some suffix2400 := by decide +kernel

private theorem ok_root_2_7_2_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.l.r T3_2.r.r T4_7.r.r T5_2.r.l suffix2400 = some suffix2401 := by decide +kernel

private theorem ok_root_2_7_2_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.l.r T3_2.r.r T4_7.r.r T5_2.r.r suffix2401 = some suffix2434 := by decide +kernel

private theorem ok_root_2_7_2_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.r.l T4_7.r.l T5_2.r.l suffix2434 = some suffix2435 := by decide +kernel

private theorem ok_root_2_7_2_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.r.l T4_7.r.l T5_2.r.r suffix2435 = some suffix2454 := by decide +kernel

private theorem ok_root_2_7_2_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.r.l T4_7.r.r T5_2.r.l suffix2454 = some suffix2455 := by decide +kernel

private theorem ok_root_2_7_2_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.r.l T4_7.r.r T5_2.r.r suffix2455 = some suffix2472 := by decide +kernel

private theorem ok_root_2_7_2_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.r.r T4_7.r.l T5_2.r.l suffix2472 = some suffix2473 := by decide +kernel

private theorem ok_root_2_7_2_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.r.r T4_7.r.l T5_2.r.r suffix2473 = some suffix2474 := by decide +kernel

private theorem ok_root_2_7_2_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.l T3_2.r.r T4_7.r.r T5_2.r.l suffix2474 = some suffix2475 := by decide +kernel

private theorem ok_root_2_7_2_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.l T3_2.r.r T4_7.r.r T5_2.r.r suffix2475 = some suffix2476 := by decide +kernel

private theorem ok_root_2_7_2_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.r.l T4_7.r.l T5_2.r.l suffix2476 = some suffix2509 := by decide +kernel

private theorem ok_root_2_7_2_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.r.l T4_7.r.l T5_2.r.r suffix2509 = some suffix2542 := by decide +kernel

private theorem ok_root_2_7_2_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.r.l T4_7.r.r T5_2.r.l suffix2542 = some suffix2543 := by decide +kernel

private theorem ok_root_2_7_2_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.r.l T4_7.r.r T5_2.r.r suffix2543 = some suffix2576 := by decide +kernel

private theorem ok_root_2_7_2_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.r.r T4_7.r.l T5_2.r.l suffix2576 = some suffix2577 := by decide +kernel

private theorem ok_root_2_7_2_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.r.r T4_7.r.l T5_2.r.r suffix2577 = some suffix2606 := by decide +kernel

private theorem ok_root_2_7_2_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.l.r T3_2.r.r T4_7.r.r T5_2.r.l suffix2606 = some suffix2607 := by decide +kernel

private theorem ok_root_2_7_2_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.l.r T3_2.r.r T4_7.r.r T5_2.r.r suffix2607 = some suffix2640 := by decide +kernel

private theorem ok_root_2_7_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_2.r T4_7.r T5_2.r suffix2209 = some suffix2640 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.l T3_2.r T4_7.r T5_2.r suffix2210 = some suffix2640
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2434)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2269)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
            · exact ok_root_2_7_2_b23_b0
            · exact ok_root_2_7_2_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_2_7_2_b23_b2
            · exact ok_root_2_7_2_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2266)
            · exact ok_root_2_7_2_b23_b4
            · exact ok_root_2_7_2_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
            · exact ok_root_2_7_2_b23_b6
            · exact ok_root_2_7_2_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2369)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2302)
            · exact ok_root_2_7_2_b23_b8
            · exact ok_root_2_7_2_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
            · exact ok_root_2_7_2_b23_b10
            · exact ok_root_2_7_2_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2370)
            · exact ok_root_2_7_2_b23_b12
            · exact ok_root_2_7_2_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2401)
            · exact ok_root_2_7_2_b23_b14
            · exact ok_root_2_7_2_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2472)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
            · exact ok_root_2_7_2_b23_b16
            · exact ok_root_2_7_2_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2455)
            · exact ok_root_2_7_2_b23_b18
            · exact ok_root_2_7_2_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2473)
            · exact ok_root_2_7_2_b23_b20
            · exact ok_root_2_7_2_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2475)
            · exact ok_root_2_7_2_b23_b22
            · exact ok_root_2_7_2_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
            · exact ok_root_2_7_2_b23_b24
            · exact ok_root_2_7_2_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2543)
            · exact ok_root_2_7_2_b23_b26
            · exact ok_root_2_7_2_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_2_7_2_b23_b28
            · exact ok_root_2_7_2_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
            · exact ok_root_2_7_2_b23_b30
            · exact ok_root_2_7_2_b23_b31

private theorem ok_root_2_7_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_2.l T4_7.l T5_2.l suffix2640 = some suffix2776 := by decide +kernel

private theorem ok_root_2_7_2_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.l.l T4_7.l.l T5_2.r.l suffix2777 = some suffix2795 := by decide +kernel

private theorem ok_root_2_7_2_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.l.l T4_7.l.l T5_2.r.r suffix2795 = some suffix2796 := by decide +kernel

private theorem ok_root_2_7_2_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.l.l T4_7.l.r T5_2.r.l suffix2796 = some suffix2826 := by decide +kernel

private theorem ok_root_2_7_2_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.l.l T4_7.l.r T5_2.r.r suffix2826 = some suffix2852 := by decide +kernel

private theorem ok_root_2_7_2_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.l.r T4_7.l.l T5_2.r.l suffix2852 = some suffix2853 := by decide +kernel

private theorem ok_root_2_7_2_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.l.r T4_7.l.l T5_2.r.r suffix2853 = some suffix2854 := by decide +kernel

private theorem ok_root_2_7_2_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.l.r T4_7.l.r T5_2.r.l suffix2854 = some suffix2887 := by decide +kernel

private theorem ok_root_2_7_2_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.l.r T4_7.l.r T5_2.r.r suffix2887 = some suffix2920 := by decide +kernel

private theorem ok_root_2_7_2_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.l.l T4_7.l.l T5_2.r.l suffix2920 = some suffix2921 := by decide +kernel

private theorem ok_root_2_7_2_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.l.l T4_7.l.l T5_2.r.r suffix2921 = some suffix2922 := by decide +kernel

private theorem ok_root_2_7_2_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.l.l T4_7.l.r T5_2.r.l suffix2922 = some suffix2923 := by decide +kernel

private theorem ok_root_2_7_2_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.l.l T4_7.l.r T5_2.r.r suffix2923 = some suffix2924 := by decide +kernel

private theorem ok_root_2_7_2_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.l.r T4_7.l.l T5_2.r.l suffix2924 = some suffix2925 := by decide +kernel

private theorem ok_root_2_7_2_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.l.r T4_7.l.l T5_2.r.r suffix2925 = some suffix2926 := by decide +kernel

private theorem ok_root_2_7_2_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.l.r T4_7.l.r T5_2.r.l suffix2926 = some suffix2927 := by decide +kernel

private theorem ok_root_2_7_2_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.l.r T4_7.l.r T5_2.r.r suffix2927 = some suffix2928 := by decide +kernel

private theorem ok_root_2_7_2_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.l.l T4_7.l.l T5_2.r.l suffix2928 = some suffix2956 := by decide +kernel

private theorem ok_root_2_7_2_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.l.l T4_7.l.l T5_2.r.r suffix2956 = some suffix2957 := by decide +kernel

private theorem ok_root_2_7_2_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.l.l T4_7.l.r T5_2.r.l suffix2957 = some suffix2990 := by decide +kernel

private theorem ok_root_2_7_2_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.l.l T4_7.l.r T5_2.r.r suffix2990 = some suffix3021 := by decide +kernel

private theorem ok_root_2_7_2_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.l.r T4_7.l.l T5_2.r.l suffix3021 = some suffix3054 := by decide +kernel

private theorem ok_root_2_7_2_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.l.r T4_7.l.l T5_2.r.r suffix3054 = some suffix3079 := by decide +kernel

private theorem ok_root_2_7_2_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.l.r T4_7.l.r T5_2.r.l suffix3079 = some suffix3112 := by decide +kernel

private theorem ok_root_2_7_2_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.l.r T4_7.l.r T5_2.r.r suffix3112 = some suffix3145 := by decide +kernel

private theorem ok_root_2_7_2_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.l.l T4_7.l.l T5_2.r.l suffix3145 = some suffix3146 := by decide +kernel

private theorem ok_root_2_7_2_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.l.l T4_7.l.l T5_2.r.r suffix3146 = some suffix3147 := by decide +kernel

private theorem ok_root_2_7_2_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.l.l T4_7.l.r T5_2.r.l suffix3147 = some suffix3148 := by decide +kernel

private theorem ok_root_2_7_2_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.l.l T4_7.l.r T5_2.r.r suffix3148 = some suffix3149 := by decide +kernel

private theorem ok_root_2_7_2_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.l.r T4_7.l.l T5_2.r.l suffix3149 = some suffix3169 := by decide +kernel

private theorem ok_root_2_7_2_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.l.r T4_7.l.l T5_2.r.r suffix3169 = some suffix3170 := by decide +kernel

private theorem ok_root_2_7_2_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.l.r T4_7.l.r T5_2.r.l suffix3170 = some suffix3203 := by decide +kernel

private theorem ok_root_2_7_2_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.l.r T4_7.l.r T5_2.r.r suffix3203 = some suffix3236 := by decide +kernel

private theorem ok_root_2_7_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_2.l T4_7.l T5_2.r suffix2776 = some suffix3236 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_2.l T4_7.l T5_2.r suffix2777 = some suffix3236
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2928)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2920)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2852)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2795)
            · exact ok_root_2_7_2_b25_b0
            · exact ok_root_2_7_2_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2826)
            · exact ok_root_2_7_2_b25_b2
            · exact ok_root_2_7_2_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
            · exact ok_root_2_7_2_b25_b4
            · exact ok_root_2_7_2_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2887)
            · exact ok_root_2_7_2_b25_b6
            · exact ok_root_2_7_2_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2924)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2921)
            · exact ok_root_2_7_2_b25_b8
            · exact ok_root_2_7_2_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2923)
            · exact ok_root_2_7_2_b25_b10
            · exact ok_root_2_7_2_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2925)
            · exact ok_root_2_7_2_b25_b12
            · exact ok_root_2_7_2_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2927)
            · exact ok_root_2_7_2_b25_b14
            · exact ok_root_2_7_2_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3145)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3021)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2956)
            · exact ok_root_2_7_2_b25_b16
            · exact ok_root_2_7_2_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2990)
            · exact ok_root_2_7_2_b25_b18
            · exact ok_root_2_7_2_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3054)
            · exact ok_root_2_7_2_b25_b20
            · exact ok_root_2_7_2_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3112)
            · exact ok_root_2_7_2_b25_b22
            · exact ok_root_2_7_2_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3146)
            · exact ok_root_2_7_2_b25_b24
            · exact ok_root_2_7_2_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
            · exact ok_root_2_7_2_b25_b26
            · exact ok_root_2_7_2_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3169)
            · exact ok_root_2_7_2_b25_b28
            · exact ok_root_2_7_2_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3203)
            · exact ok_root_2_7_2_b25_b30
            · exact ok_root_2_7_2_b25_b31

private theorem ok_root_2_7_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_2.l T4_7.r T5_2.l suffix3236 = some suffix3253 := by decide +kernel

private theorem ok_root_2_7_2_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.l suffix3254 = some suffix3276 := by decide +kernel

private theorem ok_root_2_7_2_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.r suffix3276 = some suffix3303 := by decide +kernel

private theorem ok_root_2_7_2_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.l suffix3303 = some suffix3304 := by decide +kernel

private theorem ok_root_2_7_2_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.r suffix3304 = some suffix3317 := by decide +kernel

private theorem ok_root_2_7_2_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.l suffix3317 = some suffix3350 := by decide +kernel

private theorem ok_root_2_7_2_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.r suffix3350 = some suffix3383 := by decide +kernel

private theorem ok_root_2_7_2_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.l suffix3383 = some suffix3384 := by decide +kernel

private theorem ok_root_2_7_2_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.r suffix3384 = some suffix3417 := by decide +kernel

private theorem ok_root_2_7_2_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.l suffix3417 = some suffix3418 := by decide +kernel

private theorem ok_root_2_7_2_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.r suffix3418 = some suffix3419 := by decide +kernel

private theorem ok_root_2_7_2_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.l suffix3419 = some suffix3420 := by decide +kernel

private theorem ok_root_2_7_2_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.r suffix3420 = some suffix3421 := by decide +kernel

private theorem ok_root_2_7_2_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.l suffix3421 = some suffix3422 := by decide +kernel

private theorem ok_root_2_7_2_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.r suffix3422 = some suffix3452 := by decide +kernel

private theorem ok_root_2_7_2_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.l suffix3452 = some suffix3453 := by decide +kernel

private theorem ok_root_2_7_2_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.r suffix3453 = some suffix3479 := by decide +kernel

private theorem ok_root_2_7_2_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.l suffix3479 = some suffix3506 := by decide +kernel

private theorem ok_root_2_7_2_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.r suffix3506 = some suffix3538 := by decide +kernel

private theorem ok_root_2_7_2_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.l suffix3538 = some suffix3539 := by decide +kernel

private theorem ok_root_2_7_2_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.r suffix3539 = some suffix3554 := by decide +kernel

private theorem ok_root_2_7_2_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.l suffix3554 = some suffix3587 := by decide +kernel

private theorem ok_root_2_7_2_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.r suffix3587 = some suffix3620 := by decide +kernel

private theorem ok_root_2_7_2_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.l suffix3620 = some suffix3650 := by decide +kernel

private theorem ok_root_2_7_2_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.r suffix3650 = some suffix3683 := by decide +kernel

private theorem ok_root_2_7_2_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.l suffix3683 = some suffix3684 := by decide +kernel

private theorem ok_root_2_7_2_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.r suffix3684 = some suffix3685 := by decide +kernel

private theorem ok_root_2_7_2_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.l suffix3685 = some suffix3686 := by decide +kernel

private theorem ok_root_2_7_2_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.r suffix3686 = some suffix3687 := by decide +kernel

private theorem ok_root_2_7_2_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.l suffix3687 = some suffix3720 := by decide +kernel

private theorem ok_root_2_7_2_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.r suffix3720 = some suffix3753 := by decide +kernel

private theorem ok_root_2_7_2_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.l suffix3753 = some suffix3779 := by decide +kernel

private theorem ok_root_2_7_2_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.r suffix3779 = some suffix3812 := by decide +kernel

private theorem ok_root_2_7_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_2.l T4_7.r T5_2.r suffix3253 = some suffix3812 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_2.l T4_7.r T5_2.r suffix3254 = some suffix3812
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3479)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3417)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3317)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3276)
            · exact ok_root_2_7_2_b27_b0
            · exact ok_root_2_7_2_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
            · exact ok_root_2_7_2_b27_b2
            · exact ok_root_2_7_2_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3350)
            · exact ok_root_2_7_2_b27_b4
            · exact ok_root_2_7_2_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3384)
            · exact ok_root_2_7_2_b27_b6
            · exact ok_root_2_7_2_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3418)
            · exact ok_root_2_7_2_b27_b8
            · exact ok_root_2_7_2_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3420)
            · exact ok_root_2_7_2_b27_b10
            · exact ok_root_2_7_2_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3422)
            · exact ok_root_2_7_2_b27_b12
            · exact ok_root_2_7_2_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3453)
            · exact ok_root_2_7_2_b27_b14
            · exact ok_root_2_7_2_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3683)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3506)
            · exact ok_root_2_7_2_b27_b16
            · exact ok_root_2_7_2_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3539)
            · exact ok_root_2_7_2_b27_b18
            · exact ok_root_2_7_2_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3587)
            · exact ok_root_2_7_2_b27_b20
            · exact ok_root_2_7_2_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3650)
            · exact ok_root_2_7_2_b27_b22
            · exact ok_root_2_7_2_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3687)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3684)
            · exact ok_root_2_7_2_b27_b24
            · exact ok_root_2_7_2_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3686)
            · exact ok_root_2_7_2_b27_b26
            · exact ok_root_2_7_2_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3720)
            · exact ok_root_2_7_2_b27_b28
            · exact ok_root_2_7_2_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3779)
            · exact ok_root_2_7_2_b27_b30
            · exact ok_root_2_7_2_b27_b31

private theorem ok_root_2_7_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_2.r T4_7.l T5_2.l suffix3812 = some suffix3934 := by decide +kernel

private theorem ok_root_2_7_2_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.l suffix3935 = some suffix3936 := by decide +kernel

private theorem ok_root_2_7_2_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.r suffix3936 = some suffix3937 := by decide +kernel

private theorem ok_root_2_7_2_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.l suffix3937 = some suffix3970 := by decide +kernel

private theorem ok_root_2_7_2_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.r suffix3970 = some suffix4003 := by decide +kernel

private theorem ok_root_2_7_2_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_7.l.l T5_2.r.l suffix4003 = some suffix4004 := by decide +kernel

private theorem ok_root_2_7_2_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_7.l.l T5_2.r.r suffix4004 = some suffix4005 := by decide +kernel

private theorem ok_root_2_7_2_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_7.l.r T5_2.r.l suffix4005 = some suffix4006 := by decide +kernel

private theorem ok_root_2_7_2_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_7.l.r T5_2.r.r suffix4006 = some suffix4007 := by decide +kernel

private theorem ok_root_2_7_2_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_7.l.l T5_2.r.l suffix4007 = some suffix4008 := by decide +kernel

private theorem ok_root_2_7_2_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_7.l.l T5_2.r.r suffix4008 = some suffix4009 := by decide +kernel

private theorem ok_root_2_7_2_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_7.l.r T5_2.r.l suffix4009 = some suffix4010 := by decide +kernel

private theorem ok_root_2_7_2_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_7.l.r T5_2.r.r suffix4010 = some suffix4011 := by decide +kernel

private theorem ok_root_2_7_2_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_7.l.l T5_2.r.l suffix4011 = some suffix4012 := by decide +kernel

private theorem ok_root_2_7_2_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_7.l.l T5_2.r.r suffix4012 = some suffix4013 := by decide +kernel

private theorem ok_root_2_7_2_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_7.l.r T5_2.r.l suffix4013 = some suffix4014 := by decide +kernel

private theorem ok_root_2_7_2_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_7.l.r T5_2.r.r suffix4014 = some suffix4015 := by decide +kernel

private theorem ok_root_2_7_2_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.l suffix4015 = some suffix4042 := by decide +kernel

private theorem ok_root_2_7_2_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.r suffix4042 = some suffix4061 := by decide +kernel

private theorem ok_root_2_7_2_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.l suffix4061 = some suffix4094 := by decide +kernel

private theorem ok_root_2_7_2_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.r suffix4094 = some suffix4127 := by decide +kernel

private theorem ok_root_2_7_2_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_7.l.l T5_2.r.l suffix4127 = some suffix4128 := by decide +kernel

private theorem ok_root_2_7_2_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_7.l.l T5_2.r.r suffix4128 = some suffix4129 := by decide +kernel

private theorem ok_root_2_7_2_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_7.l.r T5_2.r.l suffix4129 = some suffix4159 := by decide +kernel

private theorem ok_root_2_7_2_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_7.l.r T5_2.r.r suffix4159 = some suffix4188 := by decide +kernel

private theorem ok_root_2_7_2_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_7.l.l T5_2.r.l suffix4188 = some suffix4214 := by decide +kernel

private theorem ok_root_2_7_2_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_7.l.l T5_2.r.r suffix4214 = some suffix4215 := by decide +kernel

private theorem ok_root_2_7_2_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_7.l.r T5_2.r.l suffix4215 = some suffix4248 := by decide +kernel

private theorem ok_root_2_7_2_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_7.l.r T5_2.r.r suffix4248 = some suffix4281 := by decide +kernel

private theorem ok_root_2_7_2_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.l.l T5_2.r.l suffix4281 = some suffix4282 := by decide +kernel

private theorem ok_root_2_7_2_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.l.l T5_2.r.r suffix4282 = some suffix4283 := by decide +kernel

private theorem ok_root_2_7_2_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.l.r T5_2.r.l suffix4283 = some suffix4316 := by decide +kernel

private theorem ok_root_2_7_2_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.l.r T5_2.r.r suffix4316 = some suffix4349 := by decide +kernel

private theorem ok_root_2_7_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_2.r T4_7.l T5_2.r suffix3934 = some suffix4349 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_2.r T4_7.l T5_2.r suffix3935 = some suffix4349
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4015)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4003)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3936)
            · exact ok_root_2_7_2_b29_b0
            · exact ok_root_2_7_2_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3970)
            · exact ok_root_2_7_2_b29_b2
            · exact ok_root_2_7_2_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4004)
            · exact ok_root_2_7_2_b29_b4
            · exact ok_root_2_7_2_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4006)
            · exact ok_root_2_7_2_b29_b6
            · exact ok_root_2_7_2_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4008)
            · exact ok_root_2_7_2_b29_b8
            · exact ok_root_2_7_2_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
            · exact ok_root_2_7_2_b29_b10
            · exact ok_root_2_7_2_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4012)
            · exact ok_root_2_7_2_b29_b12
            · exact ok_root_2_7_2_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4014)
            · exact ok_root_2_7_2_b29_b14
            · exact ok_root_2_7_2_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4188)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4127)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4042)
            · exact ok_root_2_7_2_b29_b16
            · exact ok_root_2_7_2_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4094)
            · exact ok_root_2_7_2_b29_b18
            · exact ok_root_2_7_2_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4128)
            · exact ok_root_2_7_2_b29_b20
            · exact ok_root_2_7_2_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
            · exact ok_root_2_7_2_b29_b22
            · exact ok_root_2_7_2_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4281)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4214)
            · exact ok_root_2_7_2_b29_b24
            · exact ok_root_2_7_2_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4248)
            · exact ok_root_2_7_2_b29_b26
            · exact ok_root_2_7_2_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4282)
            · exact ok_root_2_7_2_b29_b28
            · exact ok_root_2_7_2_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4316)
            · exact ok_root_2_7_2_b29_b30
            · exact ok_root_2_7_2_b29_b31

private theorem ok_root_2_7_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_2.r T4_7.r T5_2.l suffix4349 = some suffix4445 := by decide +kernel

private theorem ok_root_2_7_2_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_7.r.l T5_2.r.l suffix4446 = some suffix4479 := by decide +kernel

private theorem ok_root_2_7_2_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_7.r.l T5_2.r.r suffix4479 = some suffix4512 := by decide +kernel

private theorem ok_root_2_7_2_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_7.r.r T5_2.r.l suffix4512 = some suffix4513 := by decide +kernel

private theorem ok_root_2_7_2_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_7.r.r T5_2.r.r suffix4513 = some suffix4546 := by decide +kernel

private theorem ok_root_2_7_2_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_7.r.l T5_2.r.l suffix4546 = some suffix4547 := by decide +kernel

private theorem ok_root_2_7_2_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_7.r.l T5_2.r.r suffix4547 = some suffix4580 := by decide +kernel

private theorem ok_root_2_7_2_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_7.r.r T5_2.r.l suffix4580 = some suffix4581 := by decide +kernel

private theorem ok_root_2_7_2_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_7.r.r T5_2.r.r suffix4581 = some suffix4614 := by decide +kernel

private theorem ok_root_2_7_2_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_7.r.l T5_2.r.l suffix4614 = some suffix4647 := by decide +kernel

private theorem ok_root_2_7_2_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_7.r.l T5_2.r.r suffix4647 = some suffix4680 := by decide +kernel

private theorem ok_root_2_7_2_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_7.r.r T5_2.r.l suffix4680 = some suffix4681 := by decide +kernel

private theorem ok_root_2_7_2_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_7.r.r T5_2.r.r suffix4681 = some suffix4714 := by decide +kernel

private theorem ok_root_2_7_2_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_7.r.l T5_2.r.l suffix4714 = some suffix4715 := by decide +kernel

private theorem ok_root_2_7_2_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_7.r.l T5_2.r.r suffix4715 = some suffix4748 := by decide +kernel

private theorem ok_root_2_7_2_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_7.r.r T5_2.r.l suffix4748 = some suffix4749 := by decide +kernel

private theorem ok_root_2_7_2_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_7.r.r T5_2.r.r suffix4749 = some suffix4782 := by decide +kernel

private theorem ok_root_2_7_2_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_7.r.l T5_2.r.l suffix4782 = some suffix4815 := by decide +kernel

private theorem ok_root_2_7_2_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_7.r.l T5_2.r.r suffix4815 = some suffix4848 := by decide +kernel

private theorem ok_root_2_7_2_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_7.r.r T5_2.r.l suffix4848 = some suffix4881 := by decide +kernel

private theorem ok_root_2_7_2_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_7.r.r T5_2.r.r suffix4881 = some suffix4914 := by decide +kernel

private theorem ok_root_2_7_2_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_7.r.l T5_2.r.l suffix4914 = some suffix4947 := by decide +kernel

private theorem ok_root_2_7_2_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_7.r.l T5_2.r.r suffix4947 = some suffix4980 := by decide +kernel

private theorem ok_root_2_7_2_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_7.r.r T5_2.r.l suffix4980 = some suffix5013 := by decide +kernel

private theorem ok_root_2_7_2_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_7.r.r T5_2.r.r suffix5013 = some suffix5046 := by decide +kernel

private theorem ok_root_2_7_2_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_7.r.l T5_2.r.l suffix5046 = some suffix5079 := by decide +kernel

private theorem ok_root_2_7_2_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_7.r.l T5_2.r.r suffix5079 = some suffix5112 := by decide +kernel

private theorem ok_root_2_7_2_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_7.r.r T5_2.r.l suffix5112 = some suffix5145 := by decide +kernel

private theorem ok_root_2_7_2_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_7.r.r T5_2.r.r suffix5145 = some suffix5178 := by decide +kernel

private theorem ok_root_2_7_2_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.l T5_2.r.l suffix5178 = some suffix5211 := by decide +kernel

private theorem ok_root_2_7_2_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.l T5_2.r.r suffix5211 = some suffix5244 := by decide +kernel

private theorem ok_root_2_7_2_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.r T5_2.r.l suffix5244 = some suffix5277 := by decide +kernel

private theorem ok_root_2_7_2_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.r T5_2.r.r suffix5277 = some suffix5310 := by decide +kernel

private theorem ok_root_2_7_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_2.r T4_7.r T5_2.r suffix4445 = some suffix5310 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_2.r T4_7.r T5_2.r suffix4446 = some suffix5310
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4782)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4614)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4546)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4479)
            · exact ok_root_2_7_2_b31_b0
            · exact ok_root_2_7_2_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4513)
            · exact ok_root_2_7_2_b31_b2
            · exact ok_root_2_7_2_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4547)
            · exact ok_root_2_7_2_b31_b4
            · exact ok_root_2_7_2_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
            · exact ok_root_2_7_2_b31_b6
            · exact ok_root_2_7_2_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4714)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4647)
            · exact ok_root_2_7_2_b31_b8
            · exact ok_root_2_7_2_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4681)
            · exact ok_root_2_7_2_b31_b10
            · exact ok_root_2_7_2_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4715)
            · exact ok_root_2_7_2_b31_b12
            · exact ok_root_2_7_2_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4749)
            · exact ok_root_2_7_2_b31_b14
            · exact ok_root_2_7_2_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5046)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4815)
            · exact ok_root_2_7_2_b31_b16
            · exact ok_root_2_7_2_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4881)
            · exact ok_root_2_7_2_b31_b18
            · exact ok_root_2_7_2_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4947)
            · exact ok_root_2_7_2_b31_b20
            · exact ok_root_2_7_2_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5013)
            · exact ok_root_2_7_2_b31_b22
            · exact ok_root_2_7_2_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5178)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
            · exact ok_root_2_7_2_b31_b24
            · exact ok_root_2_7_2_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5145)
            · exact ok_root_2_7_2_b31_b26
            · exact ok_root_2_7_2_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
            · exact ok_root_2_7_2_b31_b28
            · exact ok_root_2_7_2_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5277)
            · exact ok_root_2_7_2_b31_b30
            · exact ok_root_2_7_2_b31_b31

private theorem ok_root_2_7_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_2.v).add T4_7.v).add T5_2.v) T1_10 T2_11 T3_2 T4_7 T5_2 suffix322 = some suffix5310 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_11 T3_2 T4_7 T5_2 suffix323 = some suffix5310
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix753)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
            · exact ok_root_2_7_2_b0
            · exact ok_root_2_7_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
            · exact ok_root_2_7_2_b2
            · exact ok_root_2_7_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix579)
            · exact ok_root_2_7_2_b4
            · exact ok_root_2_7_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
            · exact ok_root_2_7_2_b6
            · exact ok_root_2_7_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix754)
            · exact ok_root_2_7_2_b8
            · exact ok_root_2_7_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
            · exact ok_root_2_7_2_b10
            · exact ok_root_2_7_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
            · exact ok_root_2_7_2_b12
            · exact ok_root_2_7_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_2_7_2_b14
            · exact ok_root_2_7_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2640)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix939)
            · exact ok_root_2_7_2_b16
            · exact ok_root_2_7_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1553)
            · exact ok_root_2_7_2_b18
            · exact ok_root_2_7_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2085)
            · exact ok_root_2_7_2_b20
            · exact ok_root_2_7_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2209)
            · exact ok_root_2_7_2_b22
            · exact ok_root_2_7_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2776)
            · exact ok_root_2_7_2_b24
            · exact ok_root_2_7_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
            · exact ok_root_2_7_2_b26
            · exact ok_root_2_7_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3934)
            · exact ok_root_2_7_2_b28
            · exact ok_root_2_7_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4445)
            · exact ok_root_2_7_2_b30
            · exact ok_root_2_7_2_b31

private theorem ok_root_2_7_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.l T4_7.l T5_3.l suffix5311 = some suffix5324 := by decide +kernel

private theorem ok_root_2_7_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.l T4_7.l T5_3.r suffix5324 = some suffix5325 := by decide +kernel

private theorem ok_root_2_7_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.l T4_7.r T5_3.l suffix5325 = some suffix5447 := by decide +kernel

private theorem ok_root_2_7_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.l T4_7.r T5_3.r suffix5447 = some suffix5448 := by decide +kernel

private theorem ok_root_2_7_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.r T4_7.l T5_3.l suffix5448 = some suffix5449 := by decide +kernel

private theorem ok_root_2_7_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.r T4_7.l T5_3.r suffix5449 = some suffix5449 := by decide +kernel

private theorem ok_root_2_7_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.r T4_7.r T5_3.l suffix5449 = some suffix5567 := by decide +kernel

private theorem ok_root_2_7_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.r T4_7.r T5_3.r suffix5567 = some suffix5568 := by decide +kernel

private theorem ok_root_2_7_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.l T4_7.l T5_3.l suffix5568 = some suffix5572 := by decide +kernel

private theorem ok_root_2_7_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.l T4_7.l T5_3.r suffix5572 = some suffix5572 := by decide +kernel

private theorem ok_root_2_7_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.l T4_7.r T5_3.l suffix5572 = some suffix5594 := by decide +kernel

private theorem ok_root_2_7_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.l T4_7.r T5_3.r suffix5594 = some suffix5595 := by decide +kernel

private theorem ok_root_2_7_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.r T4_7.l T5_3.l suffix5595 = some suffix5596 := by decide +kernel

private theorem ok_root_2_7_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.r T4_7.l T5_3.r suffix5596 = some suffix5596 := by decide +kernel

private theorem ok_root_2_7_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.r T4_7.r T5_3.l suffix5596 = some suffix5684 := by decide +kernel

private theorem ok_root_2_7_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.r T4_7.r T5_3.r suffix5684 = some suffix5685 := by decide +kernel

private theorem ok_root_2_7_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.l T4_7.l T5_3.l suffix5685 = some suffix5755 := by decide +kernel

private theorem ok_root_2_7_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.l T4_7.l T5_3.r suffix5755 = some suffix5756 := by decide +kernel

private theorem ok_root_2_7_3_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.l T5_3.l.l suffix5757 = some suffix5758 := by decide +kernel

private theorem ok_root_2_7_3_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.l T5_3.l.r suffix5758 = some suffix5759 := by decide +kernel

private theorem ok_root_2_7_3_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.r T5_3.l.l suffix5759 = some suffix5760 := by decide +kernel

private theorem ok_root_2_7_3_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.r T5_3.l.r suffix5760 = some suffix5761 := by decide +kernel

private theorem ok_root_2_7_3_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.l T5_3.l.l suffix5761 = some suffix5786 := by decide +kernel

private theorem ok_root_2_7_3_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.l T5_3.l.r suffix5786 = some suffix5787 := by decide +kernel

private theorem ok_root_2_7_3_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.r T5_3.l.l suffix5787 = some suffix5809 := by decide +kernel

private theorem ok_root_2_7_3_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.r T5_3.l.r suffix5809 = some suffix5810 := by decide +kernel

private theorem ok_root_2_7_3_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.l T5_3.l.l suffix5810 = some suffix5835 := by decide +kernel

private theorem ok_root_2_7_3_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.l T5_3.l.r suffix5835 = some suffix5836 := by decide +kernel

private theorem ok_root_2_7_3_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.r T5_3.l.l suffix5836 = some suffix5851 := by decide +kernel

private theorem ok_root_2_7_3_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.r T5_3.l.r suffix5851 = some suffix5852 := by decide +kernel

private theorem ok_root_2_7_3_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.l T5_3.l.l suffix5852 = some suffix5885 := by decide +kernel

private theorem ok_root_2_7_3_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.l T5_3.l.r suffix5885 = some suffix5886 := by decide +kernel

private theorem ok_root_2_7_3_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.r T5_3.l.l suffix5886 = some suffix5919 := by decide +kernel

private theorem ok_root_2_7_3_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.r T5_3.l.r suffix5919 = some suffix5939 := by decide +kernel

private theorem ok_root_2_7_3_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.l T5_3.l.l suffix5939 = some suffix5940 := by decide +kernel

private theorem ok_root_2_7_3_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.l T5_3.l.r suffix5940 = some suffix5940 := by decide +kernel

private theorem ok_root_2_7_3_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.r T5_3.l.l suffix5940 = some suffix5941 := by decide +kernel

private theorem ok_root_2_7_3_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.r T5_3.l.r suffix5941 = some suffix5941 := by decide +kernel

private theorem ok_root_2_7_3_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.l T5_3.l.l suffix5941 = some suffix5952 := by decide +kernel

private theorem ok_root_2_7_3_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.l T5_3.l.r suffix5952 = some suffix5953 := by decide +kernel

private theorem ok_root_2_7_3_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.r T5_3.l.l suffix5953 = some suffix5962 := by decide +kernel

private theorem ok_root_2_7_3_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.r T5_3.l.r suffix5962 = some suffix5963 := by decide +kernel

private theorem ok_root_2_7_3_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.l T5_3.l.l suffix5963 = some suffix5979 := by decide +kernel

private theorem ok_root_2_7_3_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.l T5_3.l.r suffix5979 = some suffix5980 := by decide +kernel

private theorem ok_root_2_7_3_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.r T5_3.l.l suffix5980 = some suffix5987 := by decide +kernel

private theorem ok_root_2_7_3_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.r T5_3.l.r suffix5987 = some suffix5988 := by decide +kernel

private theorem ok_root_2_7_3_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.l T5_3.l.l suffix5988 = some suffix6021 := by decide +kernel

private theorem ok_root_2_7_3_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.l T5_3.l.r suffix6021 = some suffix6022 := by decide +kernel

private theorem ok_root_2_7_3_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.r T5_3.l.l suffix6022 = some suffix6054 := by decide +kernel

private theorem ok_root_2_7_3_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.r T5_3.l.r suffix6054 = some suffix6065 := by decide +kernel

private theorem ok_root_2_7_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.l T4_7.r T5_3.l suffix5756 = some suffix6065 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.l T3_2.l T4_7.r T5_3.l suffix5757 = some suffix6065
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5939)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5810)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5758)
            · exact ok_root_2_7_3_b18_b0
            · exact ok_root_2_7_3_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5760)
            · exact ok_root_2_7_3_b18_b2
            · exact ok_root_2_7_3_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5786)
            · exact ok_root_2_7_3_b18_b4
            · exact ok_root_2_7_3_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5809)
            · exact ok_root_2_7_3_b18_b6
            · exact ok_root_2_7_3_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5852)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5835)
            · exact ok_root_2_7_3_b18_b8
            · exact ok_root_2_7_3_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5851)
            · exact ok_root_2_7_3_b18_b10
            · exact ok_root_2_7_3_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5885)
            · exact ok_root_2_7_3_b18_b12
            · exact ok_root_2_7_3_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5919)
            · exact ok_root_2_7_3_b18_b14
            · exact ok_root_2_7_3_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5941)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5940)
            · exact ok_root_2_7_3_b18_b16
            · exact ok_root_2_7_3_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5941)
            · exact ok_root_2_7_3_b18_b18
            · exact ok_root_2_7_3_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5952)
            · exact ok_root_2_7_3_b18_b20
            · exact ok_root_2_7_3_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5962)
            · exact ok_root_2_7_3_b18_b22
            · exact ok_root_2_7_3_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5988)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
            · exact ok_root_2_7_3_b18_b24
            · exact ok_root_2_7_3_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5987)
            · exact ok_root_2_7_3_b18_b26
            · exact ok_root_2_7_3_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6021)
            · exact ok_root_2_7_3_b18_b28
            · exact ok_root_2_7_3_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6054)
            · exact ok_root_2_7_3_b18_b30
            · exact ok_root_2_7_3_b18_b31

private theorem ok_root_2_7_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.l T4_7.r T5_3.r suffix6065 = some suffix6066 := by decide +kernel

private theorem ok_root_2_7_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.r T4_7.l T5_3.l suffix6066 = some suffix6077 := by decide +kernel

private theorem ok_root_2_7_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.r T4_7.l T5_3.r suffix6077 = some suffix6077 := by decide +kernel

private theorem ok_root_2_7_3_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_7.r.l T5_3.l.l suffix6078 = some suffix6095 := by decide +kernel

private theorem ok_root_2_7_3_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_7.r.l T5_3.l.r suffix6095 = some suffix6096 := by decide +kernel

private theorem ok_root_2_7_3_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_7.r.r T5_3.l.l suffix6096 = some suffix6116 := by decide +kernel

private theorem ok_root_2_7_3_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_7.r.r T5_3.l.r suffix6116 = some suffix6117 := by decide +kernel

private theorem ok_root_2_7_3_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.r.r T4_7.r.l T5_3.l.l suffix6117 = some suffix6118 := by decide +kernel

private theorem ok_root_2_7_3_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.r.r T4_7.r.l T5_3.l.r suffix6118 = some suffix6118 := by decide +kernel

private theorem ok_root_2_7_3_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.r.r T4_7.r.r T5_3.l.l suffix6118 = some suffix6125 := by decide +kernel

private theorem ok_root_2_7_3_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.r.r T4_7.r.r T5_3.l.r suffix6125 = some suffix6126 := by decide +kernel

private theorem ok_root_2_7_3_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.r.l T4_7.r.l T5_3.l.l suffix6126 = some suffix6159 := by decide +kernel

private theorem ok_root_2_7_3_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.r.l T4_7.r.l T5_3.l.r suffix6159 = some suffix6160 := by decide +kernel

private theorem ok_root_2_7_3_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.r.l T4_7.r.r T5_3.l.l suffix6160 = some suffix6193 := by decide +kernel

private theorem ok_root_2_7_3_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.r.l T4_7.r.r T5_3.l.r suffix6193 = some suffix6221 := by decide +kernel

private theorem ok_root_2_7_3_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.r.r T4_7.r.l T5_3.l.l suffix6221 = some suffix6244 := by decide +kernel

private theorem ok_root_2_7_3_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.r.r T4_7.r.l T5_3.l.r suffix6244 = some suffix6245 := by decide +kernel

private theorem ok_root_2_7_3_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.r.r T4_7.r.r T5_3.l.l suffix6245 = some suffix6278 := by decide +kernel

private theorem ok_root_2_7_3_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.r.r T4_7.r.r T5_3.l.r suffix6278 = some suffix6297 := by decide +kernel

private theorem ok_root_2_7_3_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.r.l T4_7.r.l T5_3.l.l suffix6297 = some suffix6303 := by decide +kernel

private theorem ok_root_2_7_3_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.r.l T4_7.r.l T5_3.l.r suffix6303 = some suffix6304 := by decide +kernel

private theorem ok_root_2_7_3_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.r.l T4_7.r.r T5_3.l.l suffix6304 = some suffix6317 := by decide +kernel

private theorem ok_root_2_7_3_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.r.l T4_7.r.r T5_3.l.r suffix6317 = some suffix6318 := by decide +kernel

private theorem ok_root_2_7_3_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.r.r T4_7.r.l T5_3.l.l suffix6318 = some suffix6319 := by decide +kernel

private theorem ok_root_2_7_3_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.r.r T4_7.r.l T5_3.l.r suffix6319 = some suffix6319 := by decide +kernel

private theorem ok_root_2_7_3_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.r.r T4_7.r.r T5_3.l.l suffix6319 = some suffix6320 := by decide +kernel

private theorem ok_root_2_7_3_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.r.r T4_7.r.r T5_3.l.r suffix6320 = some suffix6321 := by decide +kernel

private theorem ok_root_2_7_3_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.r.l T4_7.r.l T5_3.l.l suffix6321 = some suffix6353 := by decide +kernel

private theorem ok_root_2_7_3_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.r.l T4_7.r.l T5_3.l.r suffix6353 = some suffix6354 := by decide +kernel

private theorem ok_root_2_7_3_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.r.l T4_7.r.r T5_3.l.l suffix6354 = some suffix6387 := by decide +kernel

private theorem ok_root_2_7_3_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.r.l T4_7.r.r T5_3.l.r suffix6387 = some suffix6410 := by decide +kernel

private theorem ok_root_2_7_3_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.r.r T4_7.r.l T5_3.l.l suffix6410 = some suffix6411 := by decide +kernel

private theorem ok_root_2_7_3_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.r.r T4_7.r.l T5_3.l.r suffix6411 = some suffix6412 := by decide +kernel

private theorem ok_root_2_7_3_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.r.r T4_7.r.r T5_3.l.l suffix6412 = some suffix6444 := by decide +kernel

private theorem ok_root_2_7_3_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.r.r T4_7.r.r T5_3.l.r suffix6444 = some suffix6461 := by decide +kernel

private theorem ok_root_2_7_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.r T4_7.r T5_3.l suffix6077 = some suffix6461 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.l T3_2.r T4_7.r T5_3.l suffix6078 = some suffix6461
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6297)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6126)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6095)
            · exact ok_root_2_7_3_b22_b0
            · exact ok_root_2_7_3_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6116)
            · exact ok_root_2_7_3_b22_b2
            · exact ok_root_2_7_3_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6118)
            · exact ok_root_2_7_3_b22_b4
            · exact ok_root_2_7_3_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6125)
            · exact ok_root_2_7_3_b22_b6
            · exact ok_root_2_7_3_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6159)
            · exact ok_root_2_7_3_b22_b8
            · exact ok_root_2_7_3_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6193)
            · exact ok_root_2_7_3_b22_b10
            · exact ok_root_2_7_3_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6244)
            · exact ok_root_2_7_3_b22_b12
            · exact ok_root_2_7_3_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6278)
            · exact ok_root_2_7_3_b22_b14
            · exact ok_root_2_7_3_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6321)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6303)
            · exact ok_root_2_7_3_b22_b16
            · exact ok_root_2_7_3_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6317)
            · exact ok_root_2_7_3_b22_b18
            · exact ok_root_2_7_3_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6319)
            · exact ok_root_2_7_3_b22_b20
            · exact ok_root_2_7_3_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6320)
            · exact ok_root_2_7_3_b22_b22
            · exact ok_root_2_7_3_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6410)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6353)
            · exact ok_root_2_7_3_b22_b24
            · exact ok_root_2_7_3_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6387)
            · exact ok_root_2_7_3_b22_b26
            · exact ok_root_2_7_3_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6411)
            · exact ok_root_2_7_3_b22_b28
            · exact ok_root_2_7_3_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6444)
            · exact ok_root_2_7_3_b22_b30
            · exact ok_root_2_7_3_b22_b31

private theorem ok_root_2_7_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.r T4_7.r T5_3.r suffix6461 = some suffix6462 := by decide +kernel

private theorem ok_root_2_7_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_10.r T2_11.r T3_2.l T4_7.l T5_3.l suffix6462 = some suffix6503 := by decide +kernel

private theorem ok_root_2_7_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_10.r T2_11.r T3_2.l T4_7.l T5_3.r suffix6503 = some suffix6503 := by decide +kernel

private theorem ok_root_2_7_3_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_2.l.l T4_7.r.l T5_3.l.l suffix6504 = some suffix6520 := by decide +kernel

private theorem ok_root_2_7_3_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_2.l.l T4_7.r.l T5_3.l.r suffix6520 = some suffix6521 := by decide +kernel

private theorem ok_root_2_7_3_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_2.l.l T4_7.r.r T5_3.l.l suffix6521 = some suffix6531 := by decide +kernel

private theorem ok_root_2_7_3_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_2.l.l T4_7.r.r T5_3.l.r suffix6531 = some suffix6532 := by decide +kernel

private theorem ok_root_2_7_3_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_2.l.r T4_7.r.l T5_3.l.l suffix6532 = some suffix6565 := by decide +kernel

private theorem ok_root_2_7_3_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_2.l.r T4_7.r.l T5_3.l.r suffix6565 = some suffix6566 := by decide +kernel

private theorem ok_root_2_7_3_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_2.l.r T4_7.r.r T5_3.l.l suffix6566 = some suffix6598 := by decide +kernel

private theorem ok_root_2_7_3_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_2.l.r T4_7.r.r T5_3.l.r suffix6598 = some suffix6599 := by decide +kernel

private theorem ok_root_2_7_3_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_2.l.l T4_7.r.l T5_3.l.l suffix6599 = some suffix6600 := by decide +kernel

private theorem ok_root_2_7_3_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_2.l.l T4_7.r.l T5_3.l.r suffix6600 = some suffix6600 := by decide +kernel

private theorem ok_root_2_7_3_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_2.l.l T4_7.r.r T5_3.l.l suffix6600 = some suffix6601 := by decide +kernel

private theorem ok_root_2_7_3_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_2.l.l T4_7.r.r T5_3.l.r suffix6601 = some suffix6601 := by decide +kernel

private theorem ok_root_2_7_3_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_2.l.r T4_7.r.l T5_3.l.l suffix6601 = some suffix6624 := by decide +kernel

private theorem ok_root_2_7_3_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_2.l.r T4_7.r.l T5_3.l.r suffix6624 = some suffix6625 := by decide +kernel

private theorem ok_root_2_7_3_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_2.l.r T4_7.r.r T5_3.l.l suffix6625 = some suffix6643 := by decide +kernel

private theorem ok_root_2_7_3_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_2.l.r T4_7.r.r T5_3.l.r suffix6643 = some suffix6644 := by decide +kernel

private theorem ok_root_2_7_3_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_2.l.l T4_7.r.l T5_3.l.l suffix6644 = some suffix6661 := by decide +kernel

private theorem ok_root_2_7_3_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_2.l.l T4_7.r.l T5_3.l.r suffix6661 = some suffix6662 := by decide +kernel

private theorem ok_root_2_7_3_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_2.l.l T4_7.r.r T5_3.l.l suffix6662 = some suffix6663 := by decide +kernel

private theorem ok_root_2_7_3_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_2.l.l T4_7.r.r T5_3.l.r suffix6663 = some suffix6664 := by decide +kernel

private theorem ok_root_2_7_3_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_2.l.r T4_7.r.l T5_3.l.l suffix6664 = some suffix6697 := by decide +kernel

private theorem ok_root_2_7_3_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_2.l.r T4_7.r.l T5_3.l.r suffix6697 = some suffix6698 := by decide +kernel

private theorem ok_root_2_7_3_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_2.l.r T4_7.r.r T5_3.l.l suffix6698 = some suffix6731 := by decide +kernel

private theorem ok_root_2_7_3_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_2.l.r T4_7.r.r T5_3.l.r suffix6731 = some suffix6752 := by decide +kernel

private theorem ok_root_2_7_3_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_2.l.l T4_7.r.l T5_3.l.l suffix6752 = some suffix6753 := by decide +kernel

private theorem ok_root_2_7_3_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_2.l.l T4_7.r.l T5_3.l.r suffix6753 = some suffix6753 := by decide +kernel

private theorem ok_root_2_7_3_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_2.l.l T4_7.r.r T5_3.l.l suffix6753 = some suffix6754 := by decide +kernel

private theorem ok_root_2_7_3_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_2.l.l T4_7.r.r T5_3.l.r suffix6754 = some suffix6755 := by decide +kernel

private theorem ok_root_2_7_3_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_2.l.r T4_7.r.l T5_3.l.l suffix6755 = some suffix6786 := by decide +kernel

private theorem ok_root_2_7_3_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_2.l.r T4_7.r.l T5_3.l.r suffix6786 = some suffix6787 := by decide +kernel

private theorem ok_root_2_7_3_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_2.l.r T4_7.r.r T5_3.l.l suffix6787 = some suffix6820 := by decide +kernel

private theorem ok_root_2_7_3_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_2.l.r T4_7.r.r T5_3.l.r suffix6820 = some suffix6821 := by decide +kernel

private theorem ok_root_2_7_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_10.r T2_11.r T3_2.l T4_7.r T5_3.l suffix6503 = some suffix6821 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_2.l T4_7.r T5_3.l suffix6504 = some suffix6821
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6644)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6599)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6520)
            · exact ok_root_2_7_3_b26_b0
            · exact ok_root_2_7_3_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6531)
            · exact ok_root_2_7_3_b26_b2
            · exact ok_root_2_7_3_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6565)
            · exact ok_root_2_7_3_b26_b4
            · exact ok_root_2_7_3_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6598)
            · exact ok_root_2_7_3_b26_b6
            · exact ok_root_2_7_3_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6601)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6600)
            · exact ok_root_2_7_3_b26_b8
            · exact ok_root_2_7_3_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6601)
            · exact ok_root_2_7_3_b26_b10
            · exact ok_root_2_7_3_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6624)
            · exact ok_root_2_7_3_b26_b12
            · exact ok_root_2_7_3_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6643)
            · exact ok_root_2_7_3_b26_b14
            · exact ok_root_2_7_3_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6752)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6664)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6661)
            · exact ok_root_2_7_3_b26_b16
            · exact ok_root_2_7_3_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6663)
            · exact ok_root_2_7_3_b26_b18
            · exact ok_root_2_7_3_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6697)
            · exact ok_root_2_7_3_b26_b20
            · exact ok_root_2_7_3_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6731)
            · exact ok_root_2_7_3_b26_b22
            · exact ok_root_2_7_3_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6755)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6753)
            · exact ok_root_2_7_3_b26_b24
            · exact ok_root_2_7_3_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6754)
            · exact ok_root_2_7_3_b26_b26
            · exact ok_root_2_7_3_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6786)
            · exact ok_root_2_7_3_b26_b28
            · exact ok_root_2_7_3_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6820)
            · exact ok_root_2_7_3_b26_b30
            · exact ok_root_2_7_3_b26_b31

private theorem ok_root_2_7_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_10.r T2_11.r T3_2.l T4_7.r T5_3.r suffix6821 = some suffix6822 := by decide +kernel

private theorem ok_root_2_7_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_10.r T2_11.r T3_2.r T4_7.l T5_3.l suffix6822 = some suffix6866 := by decide +kernel

private theorem ok_root_2_7_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_10.r T2_11.r T3_2.r T4_7.l T5_3.r suffix6866 = some suffix6867 := by decide +kernel

private theorem ok_root_2_7_3_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_7.r.l T5_3.l.l suffix6868 = some suffix6901 := by decide +kernel

private theorem ok_root_2_7_3_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_7.r.l T5_3.l.r suffix6901 = some suffix6902 := by decide +kernel

private theorem ok_root_2_7_3_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_7.r.r T5_3.l.l suffix6902 = some suffix6935 := by decide +kernel

private theorem ok_root_2_7_3_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_7.r.r T5_3.l.r suffix6935 = some suffix6968 := by decide +kernel

private theorem ok_root_2_7_3_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_7.r.l T5_3.l.l suffix6968 = some suffix7001 := by decide +kernel

private theorem ok_root_2_7_3_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_7.r.l T5_3.l.r suffix7001 = some suffix7002 := by decide +kernel

private theorem ok_root_2_7_3_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_7.r.r T5_3.l.l suffix7002 = some suffix7035 := by decide +kernel

private theorem ok_root_2_7_3_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_7.r.r T5_3.l.r suffix7035 = some suffix7066 := by decide +kernel

private theorem ok_root_2_7_3_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_7.r.l T5_3.l.l suffix7066 = some suffix7098 := by decide +kernel

private theorem ok_root_2_7_3_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_7.r.l T5_3.l.r suffix7098 = some suffix7099 := by decide +kernel

private theorem ok_root_2_7_3_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_7.r.r T5_3.l.l suffix7099 = some suffix7132 := by decide +kernel

private theorem ok_root_2_7_3_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_7.r.r T5_3.l.r suffix7132 = some suffix7133 := by decide +kernel

private theorem ok_root_2_7_3_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_7.r.l T5_3.l.l suffix7133 = some suffix7134 := by decide +kernel

private theorem ok_root_2_7_3_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_7.r.l T5_3.l.r suffix7134 = some suffix7135 := by decide +kernel

private theorem ok_root_2_7_3_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_7.r.r T5_3.l.l suffix7135 = some suffix7168 := by decide +kernel

private theorem ok_root_2_7_3_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_7.r.r T5_3.l.r suffix7168 = some suffix7199 := by decide +kernel

private theorem ok_root_2_7_3_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_7.r.l T5_3.l.l suffix7199 = some suffix7232 := by decide +kernel

private theorem ok_root_2_7_3_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_7.r.l T5_3.l.r suffix7232 = some suffix7233 := by decide +kernel

private theorem ok_root_2_7_3_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_7.r.r T5_3.l.l suffix7233 = some suffix7266 := by decide +kernel

private theorem ok_root_2_7_3_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_7.r.r T5_3.l.r suffix7266 = some suffix7299 := by decide +kernel

private theorem ok_root_2_7_3_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_7.r.l T5_3.l.l suffix7299 = some suffix7332 := by decide +kernel

private theorem ok_root_2_7_3_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_7.r.l T5_3.l.r suffix7332 = some suffix7333 := by decide +kernel

private theorem ok_root_2_7_3_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_7.r.r T5_3.l.l suffix7333 = some suffix7366 := by decide +kernel

private theorem ok_root_2_7_3_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_7.r.r T5_3.l.r suffix7366 = some suffix7399 := by decide +kernel

private theorem ok_root_2_7_3_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_7.r.l T5_3.l.l suffix7399 = some suffix7432 := by decide +kernel

private theorem ok_root_2_7_3_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_7.r.l T5_3.l.r suffix7432 = some suffix7433 := by decide +kernel

private theorem ok_root_2_7_3_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_7.r.r T5_3.l.l suffix7433 = some suffix7466 := by decide +kernel

private theorem ok_root_2_7_3_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_7.r.r T5_3.l.r suffix7466 = some suffix7499 := by decide +kernel

private theorem ok_root_2_7_3_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.l T5_3.l.l suffix7499 = some suffix7532 := by decide +kernel

private theorem ok_root_2_7_3_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.l T5_3.l.r suffix7532 = some suffix7533 := by decide +kernel

private theorem ok_root_2_7_3_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.r T5_3.l.l suffix7533 = some suffix7566 := by decide +kernel

private theorem ok_root_2_7_3_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.r T5_3.l.r suffix7566 = some suffix7599 := by decide +kernel

private theorem ok_root_2_7_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_10.r T2_11.r T3_2.r T4_7.r T5_3.l suffix6867 = some suffix7599 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_2.r T4_7.r T5_3.l suffix6868 = some suffix7599
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7199)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6968)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6901)
            · exact ok_root_2_7_3_b30_b0
            · exact ok_root_2_7_3_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6935)
            · exact ok_root_2_7_3_b30_b2
            · exact ok_root_2_7_3_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7001)
            · exact ok_root_2_7_3_b30_b4
            · exact ok_root_2_7_3_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7035)
            · exact ok_root_2_7_3_b30_b6
            · exact ok_root_2_7_3_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7133)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7098)
            · exact ok_root_2_7_3_b30_b8
            · exact ok_root_2_7_3_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7132)
            · exact ok_root_2_7_3_b30_b10
            · exact ok_root_2_7_3_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7134)
            · exact ok_root_2_7_3_b30_b12
            · exact ok_root_2_7_3_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7168)
            · exact ok_root_2_7_3_b30_b14
            · exact ok_root_2_7_3_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7399)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7299)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7232)
            · exact ok_root_2_7_3_b30_b16
            · exact ok_root_2_7_3_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
            · exact ok_root_2_7_3_b30_b18
            · exact ok_root_2_7_3_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7332)
            · exact ok_root_2_7_3_b30_b20
            · exact ok_root_2_7_3_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7366)
            · exact ok_root_2_7_3_b30_b22
            · exact ok_root_2_7_3_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7432)
            · exact ok_root_2_7_3_b30_b24
            · exact ok_root_2_7_3_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7466)
            · exact ok_root_2_7_3_b30_b26
            · exact ok_root_2_7_3_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
            · exact ok_root_2_7_3_b30_b28
            · exact ok_root_2_7_3_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7566)
            · exact ok_root_2_7_3_b30_b30
            · exact ok_root_2_7_3_b30_b31

private theorem ok_root_2_7_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_10.r T2_11.r T3_2.r T4_7.r T5_3.r suffix7599 = some suffix7600 := by decide +kernel

private theorem ok_root_2_7_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_2.v).add T4_7.v).add T5_3.v) T1_10 T2_11 T3_2 T4_7 T5_3 suffix5310 = some suffix7600 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_11 T3_2 T4_7 T5_3 suffix5311 = some suffix7600
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5685)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5568)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5324)
            · exact ok_root_2_7_3_b0
            · exact ok_root_2_7_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5447)
            · exact ok_root_2_7_3_b2
            · exact ok_root_2_7_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5449)
            · exact ok_root_2_7_3_b4
            · exact ok_root_2_7_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5567)
            · exact ok_root_2_7_3_b6
            · exact ok_root_2_7_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5595)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5572)
            · exact ok_root_2_7_3_b8
            · exact ok_root_2_7_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5594)
            · exact ok_root_2_7_3_b10
            · exact ok_root_2_7_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5596)
            · exact ok_root_2_7_3_b12
            · exact ok_root_2_7_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5684)
            · exact ok_root_2_7_3_b14
            · exact ok_root_2_7_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6462)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5755)
            · exact ok_root_2_7_3_b16
            · exact ok_root_2_7_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6065)
            · exact ok_root_2_7_3_b18
            · exact ok_root_2_7_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
            · exact ok_root_2_7_3_b20
            · exact ok_root_2_7_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6461)
            · exact ok_root_2_7_3_b22
            · exact ok_root_2_7_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6503)
            · exact ok_root_2_7_3_b24
            · exact ok_root_2_7_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6821)
            · exact ok_root_2_7_3_b26
            · exact ok_root_2_7_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6866)
            · exact ok_root_2_7_3_b28
            · exact ok_root_2_7_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7599)
            · exact ok_root_2_7_3_b30
            · exact ok_root_2_7_3_b31

private theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix7600 = some suffix7601 := by decide +kernel

private theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix7601 = some suffix7601 := by decide +kernel

private theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix7601 = some suffix7601 := by decide +kernel

private theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix7601 = some suffix7601 := by decide +kernel

private theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix7601 = some suffix7601 := by decide +kernel

private theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix7601 = some suffix7601 := by decide +kernel

private theorem ok_root_2_7_10 : run_root_2_7 T5_10 suffix7601 = some suffix7601 := by decide +kernel

private theorem ok_root_2_7_11 : run_root_2_7 T5_11 suffix7601 = some suffix7601 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix309 = some suffix7601 := by
  have h12 : allH [] run_root_2_7 suffix7601 = some suffix7601 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_2.v).add T4_8.v).add v.v) T1_10 T2_11 T3_2 T4_8 v

private theorem ok_root_2_8_0 : run_root_2_8 T5_0 suffix7601 = some suffix7601 := by decide +kernel

private theorem ok_root_2_8_1 : run_root_2_8 T5_1 suffix7601 = some suffix7602 := by decide +kernel

private theorem ok_root_2_8_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.l T4_8.l T5_2.l suffix7603 = some suffix7604 := by decide +kernel

private theorem ok_root_2_8_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.l T4_8.l T5_2.r suffix7604 = some suffix7611 := by decide +kernel

private theorem ok_root_2_8_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.l T4_8.r T5_2.l suffix7611 = some suffix7611 := by decide +kernel

private theorem ok_root_2_8_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.l T4_8.r T5_2.r suffix7611 = some suffix7611 := by decide +kernel

private theorem ok_root_2_8_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.r T4_8.l T5_2.l suffix7611 = some suffix7612 := by decide +kernel

private theorem ok_root_2_8_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.r T4_8.l T5_2.r suffix7612 = some suffix7655 := by decide +kernel

private theorem ok_root_2_8_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_2.r T4_8.r T5_2.l suffix7655 = some suffix7655 := by decide +kernel

private theorem ok_root_2_8_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_2.r T4_8.r T5_2.r suffix7655 = some suffix7656 := by decide +kernel

private theorem ok_root_2_8_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.l T4_8.l T5_2.l suffix7656 = some suffix7656 := by decide +kernel

private theorem ok_root_2_8_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.l T4_8.l T5_2.r suffix7656 = some suffix7660 := by decide +kernel

private theorem ok_root_2_8_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.l T4_8.r T5_2.l suffix7660 = some suffix7660 := by decide +kernel

private theorem ok_root_2_8_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.l T4_8.r T5_2.r suffix7660 = some suffix7660 := by decide +kernel

private theorem ok_root_2_8_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.r T4_8.l T5_2.l suffix7660 = some suffix7661 := by decide +kernel

private theorem ok_root_2_8_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.r T4_8.l T5_2.r suffix7661 = some suffix7705 := by decide +kernel

private theorem ok_root_2_8_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_2.r T4_8.r T5_2.l suffix7705 = some suffix7705 := by decide +kernel

private theorem ok_root_2_8_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_2.r T4_8.r T5_2.r suffix7705 = some suffix7706 := by decide +kernel

private theorem ok_root_2_8_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_2.l T4_8.l T5_2.l suffix7706 = some suffix7707 := by decide +kernel

private theorem ok_root_2_8_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_2.l T4_8.l T5_2.r suffix7707 = some suffix7740 := by decide +kernel

private theorem ok_root_2_8_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_2.l T4_8.r T5_2.l suffix7740 = some suffix7740 := by decide +kernel

private theorem ok_root_2_8_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_2.l T4_8.r T5_2.r suffix7740 = some suffix7740 := by decide +kernel

private theorem ok_root_2_8_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_2.r T4_8.l T5_2.l suffix7740 = some suffix7741 := by decide +kernel

private theorem ok_root_2_8_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_2.r T4_8.l T5_2.r suffix7741 = some suffix7864 := by decide +kernel

private theorem ok_root_2_8_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_2.r T4_8.r T5_2.l suffix7864 = some suffix7864 := by decide +kernel

private theorem ok_root_2_8_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_2.r T4_8.r T5_2.r suffix7864 = some suffix7865 := by decide +kernel

private theorem ok_root_2_8_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_2.l T4_8.l T5_2.l suffix7865 = some suffix7866 := by decide +kernel

private theorem ok_root_2_8_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_2.l T4_8.l T5_2.r suffix7866 = some suffix7902 := by decide +kernel

private theorem ok_root_2_8_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_2.l T4_8.r T5_2.l suffix7902 = some suffix7902 := by decide +kernel

private theorem ok_root_2_8_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_2.l T4_8.r T5_2.r suffix7902 = some suffix7902 := by decide +kernel

private theorem ok_root_2_8_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_2.r T4_8.l T5_2.l suffix7902 = some suffix7911 := by decide +kernel

private theorem ok_root_2_8_2_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_8.l.l T5_2.r.l suffix7912 = some suffix7913 := by decide +kernel

private theorem ok_root_2_8_2_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_8.l.l T5_2.r.r suffix7913 = some suffix7946 := by decide +kernel

private theorem ok_root_2_8_2_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_8.l.r T5_2.r.l suffix7946 = some suffix7947 := by decide +kernel

private theorem ok_root_2_8_2_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_8.l.r T5_2.r.r suffix7947 = some suffix7948 := by decide +kernel

private theorem ok_root_2_8_2_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_8.l.l T5_2.r.l suffix7948 = some suffix7949 := by decide +kernel

private theorem ok_root_2_8_2_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_8.l.l T5_2.r.r suffix7949 = some suffix7982 := by decide +kernel

private theorem ok_root_2_8_2_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_8.l.r T5_2.r.l suffix7982 = some suffix7983 := by decide +kernel

private theorem ok_root_2_8_2_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_8.l.r T5_2.r.r suffix7983 = some suffix7984 := by decide +kernel

private theorem ok_root_2_8_2_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_8.l.l T5_2.r.l suffix7984 = some suffix7985 := by decide +kernel

private theorem ok_root_2_8_2_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_8.l.l T5_2.r.r suffix7985 = some suffix8016 := by decide +kernel

private theorem ok_root_2_8_2_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_8.l.r T5_2.r.l suffix8016 = some suffix8016 := by decide +kernel

private theorem ok_root_2_8_2_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_8.l.r T5_2.r.r suffix8016 = some suffix8017 := by decide +kernel

private theorem ok_root_2_8_2_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_8.l.l T5_2.r.l suffix8017 = some suffix8018 := by decide +kernel

private theorem ok_root_2_8_2_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_8.l.l T5_2.r.r suffix8018 = some suffix8051 := by decide +kernel

private theorem ok_root_2_8_2_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_8.l.r T5_2.r.l suffix8051 = some suffix8052 := by decide +kernel

private theorem ok_root_2_8_2_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_8.l.r T5_2.r.r suffix8052 = some suffix8053 := by decide +kernel

private theorem ok_root_2_8_2_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_8.l.l T5_2.r.l suffix8053 = some suffix8054 := by decide +kernel

private theorem ok_root_2_8_2_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_8.l.l T5_2.r.r suffix8054 = some suffix8087 := by decide +kernel

private theorem ok_root_2_8_2_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_8.l.r T5_2.r.l suffix8087 = some suffix8088 := by decide +kernel

private theorem ok_root_2_8_2_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_8.l.r T5_2.r.r suffix8088 = some suffix8089 := by decide +kernel

private theorem ok_root_2_8_2_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_8.l.l T5_2.r.l suffix8089 = some suffix8090 := by decide +kernel

private theorem ok_root_2_8_2_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_8.l.l T5_2.r.r suffix8090 = some suffix8123 := by decide +kernel

private theorem ok_root_2_8_2_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_8.l.r T5_2.r.l suffix8123 = some suffix8124 := by decide +kernel

private theorem ok_root_2_8_2_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_8.l.r T5_2.r.r suffix8124 = some suffix8125 := by decide +kernel

private theorem ok_root_2_8_2_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_8.l.l T5_2.r.l suffix8125 = some suffix8126 := by decide +kernel

private theorem ok_root_2_8_2_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_8.l.l T5_2.r.r suffix8126 = some suffix8159 := by decide +kernel

private theorem ok_root_2_8_2_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_8.l.r T5_2.r.l suffix8159 = some suffix8160 := by decide +kernel

private theorem ok_root_2_8_2_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_8.l.r T5_2.r.r suffix8160 = some suffix8161 := by decide +kernel

private theorem ok_root_2_8_2_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_8.l.l T5_2.r.l suffix8161 = some suffix8194 := by decide +kernel

private theorem ok_root_2_8_2_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_8.l.l T5_2.r.r suffix8194 = some suffix8227 := by decide +kernel

private theorem ok_root_2_8_2_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_8.l.r T5_2.r.l suffix8227 = some suffix8228 := by decide +kernel

private theorem ok_root_2_8_2_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_8.l.r T5_2.r.r suffix8228 = some suffix8229 := by decide +kernel

private theorem ok_root_2_8_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_2.r T4_8.l T5_2.r suffix7911 = some suffix8229 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_2.r T4_8.l T5_2.r suffix7912 = some suffix8229
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8053)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7984)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7913)
            · exact ok_root_2_8_2_b29_b0
            · exact ok_root_2_8_2_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
            · exact ok_root_2_8_2_b29_b2
            · exact ok_root_2_8_2_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7949)
            · exact ok_root_2_8_2_b29_b4
            · exact ok_root_2_8_2_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7983)
            · exact ok_root_2_8_2_b29_b6
            · exact ok_root_2_8_2_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7985)
            · exact ok_root_2_8_2_b29_b8
            · exact ok_root_2_8_2_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8016)
            · exact ok_root_2_8_2_b29_b10
            · exact ok_root_2_8_2_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8018)
            · exact ok_root_2_8_2_b29_b12
            · exact ok_root_2_8_2_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8052)
            · exact ok_root_2_8_2_b29_b14
            · exact ok_root_2_8_2_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8125)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8054)
            · exact ok_root_2_8_2_b29_b16
            · exact ok_root_2_8_2_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8088)
            · exact ok_root_2_8_2_b29_b18
            · exact ok_root_2_8_2_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8090)
            · exact ok_root_2_8_2_b29_b20
            · exact ok_root_2_8_2_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8124)
            · exact ok_root_2_8_2_b29_b22
            · exact ok_root_2_8_2_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8161)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8126)
            · exact ok_root_2_8_2_b29_b24
            · exact ok_root_2_8_2_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8160)
            · exact ok_root_2_8_2_b29_b26
            · exact ok_root_2_8_2_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
            · exact ok_root_2_8_2_b29_b28
            · exact ok_root_2_8_2_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8228)
            · exact ok_root_2_8_2_b29_b30
            · exact ok_root_2_8_2_b29_b31

private theorem ok_root_2_8_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_2.r T4_8.r T5_2.l suffix8229 = some suffix8229 := by decide +kernel

private theorem ok_root_2_8_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_2.r T4_8.r T5_2.r suffix8229 = some suffix8230 := by decide +kernel

private theorem ok_root_2_8_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_2.v).add T4_8.v).add T5_2.v) T1_10 T2_11 T3_2 T4_8 T5_2 suffix7602 = some suffix8230 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_11 T3_2 T4_8 T5_2 suffix7603 = some suffix8230
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7656)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7604)
            · exact ok_root_2_8_2_b0
            · exact ok_root_2_8_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7611)
            · exact ok_root_2_8_2_b2
            · exact ok_root_2_8_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7612)
            · exact ok_root_2_8_2_b4
            · exact ok_root_2_8_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7655)
            · exact ok_root_2_8_2_b6
            · exact ok_root_2_8_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7656)
            · exact ok_root_2_8_2_b8
            · exact ok_root_2_8_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7660)
            · exact ok_root_2_8_2_b10
            · exact ok_root_2_8_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7661)
            · exact ok_root_2_8_2_b12
            · exact ok_root_2_8_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7705)
            · exact ok_root_2_8_2_b14
            · exact ok_root_2_8_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7865)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7707)
            · exact ok_root_2_8_2_b16
            · exact ok_root_2_8_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7740)
            · exact ok_root_2_8_2_b18
            · exact ok_root_2_8_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7741)
            · exact ok_root_2_8_2_b20
            · exact ok_root_2_8_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7864)
            · exact ok_root_2_8_2_b22
            · exact ok_root_2_8_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7866)
            · exact ok_root_2_8_2_b24
            · exact ok_root_2_8_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7902)
            · exact ok_root_2_8_2_b26
            · exact ok_root_2_8_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7911)
            · exact ok_root_2_8_2_b28
            · exact ok_root_2_8_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8229)
            · exact ok_root_2_8_2_b30
            · exact ok_root_2_8_2_b31

private theorem ok_root_2_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.l T4_8.l T5_3.l suffix8231 = some suffix8252 := by decide +kernel

private theorem ok_root_2_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.l T4_8.l T5_3.r suffix8252 = some suffix8253 := by decide +kernel

private theorem ok_root_2_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.l T4_8.r T5_3.l suffix8253 = some suffix8254 := by decide +kernel

private theorem ok_root_2_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.l T4_8.r T5_3.r suffix8254 = some suffix8255 := by decide +kernel

private theorem ok_root_2_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.r T4_8.l T5_3.l suffix8255 = some suffix8366 := by decide +kernel

private theorem ok_root_2_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.r T4_8.l T5_3.r suffix8366 = some suffix8367 := by decide +kernel

private theorem ok_root_2_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.r T4_8.r T5_3.l suffix8367 = some suffix8368 := by decide +kernel

private theorem ok_root_2_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.r T4_8.r T5_3.r suffix8368 = some suffix8369 := by decide +kernel

private theorem ok_root_2_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.l T4_8.l T5_3.l suffix8369 = some suffix8374 := by decide +kernel

private theorem ok_root_2_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.l T4_8.l T5_3.r suffix8374 = some suffix8375 := by decide +kernel

private theorem ok_root_2_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.l T4_8.r T5_3.l suffix8375 = some suffix8375 := by decide +kernel

private theorem ok_root_2_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.l T4_8.r T5_3.r suffix8375 = some suffix8375 := by decide +kernel

private theorem ok_root_2_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.r T4_8.l T5_3.l suffix8375 = some suffix8584 := by decide +kernel

private theorem ok_root_2_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.r T4_8.l T5_3.r suffix8584 = some suffix8591 := by decide +kernel

private theorem ok_root_2_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.r T4_8.r T5_3.l suffix8591 = some suffix8596 := by decide +kernel

private theorem ok_root_2_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.r T4_8.r T5_3.r suffix8596 = some suffix8598 := by decide +kernel

private theorem ok_root_2_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.l T4_8.l T5_3.l suffix8598 = some suffix8671 := by decide +kernel

private theorem ok_root_2_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.l T4_8.l T5_3.r suffix8671 = some suffix8674 := by decide +kernel

private theorem ok_root_2_8_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.l T4_8.r T5_3.l suffix8674 = some suffix8675 := by decide +kernel

private theorem ok_root_2_8_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.l T4_8.r T5_3.r suffix8675 = some suffix8676 := by decide +kernel

private theorem ok_root_2_8_3_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_8.l.l T5_3.l.l suffix8677 = some suffix8688 := by decide +kernel

private theorem ok_root_2_8_3_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_8.l.l T5_3.l.r suffix8688 = some suffix8689 := by decide +kernel

private theorem ok_root_2_8_3_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_8.l.r T5_3.l.l suffix8689 = some suffix8690 := by decide +kernel

private theorem ok_root_2_8_3_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_8.l.r T5_3.l.r suffix8690 = some suffix8691 := by decide +kernel

private theorem ok_root_2_8_3_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.r.r T4_8.l.l T5_3.l.l suffix8691 = some suffix8692 := by decide +kernel

private theorem ok_root_2_8_3_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.r.r T4_8.l.l T5_3.l.r suffix8692 = some suffix8693 := by decide +kernel

private theorem ok_root_2_8_3_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.r.r T4_8.l.r T5_3.l.l suffix8693 = some suffix8694 := by decide +kernel

private theorem ok_root_2_8_3_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.r.r T4_8.l.r T5_3.l.r suffix8694 = some suffix8695 := by decide +kernel

private theorem ok_root_2_8_3_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.r.l T4_8.l.l T5_3.l.l suffix8695 = some suffix8728 := by decide +kernel

private theorem ok_root_2_8_3_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.r.l T4_8.l.l T5_3.l.r suffix8728 = some suffix8758 := by decide +kernel

private theorem ok_root_2_8_3_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.r.l T4_8.l.r T5_3.l.l suffix8758 = some suffix8770 := by decide +kernel

private theorem ok_root_2_8_3_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.r.l T4_8.l.r T5_3.l.r suffix8770 = some suffix8779 := by decide +kernel

private theorem ok_root_2_8_3_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.r.r T4_8.l.l T5_3.l.l suffix8779 = some suffix8812 := by decide +kernel

private theorem ok_root_2_8_3_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.r.r T4_8.l.l T5_3.l.r suffix8812 = some suffix8839 := by decide +kernel

private theorem ok_root_2_8_3_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.r.r T4_8.l.r T5_3.l.l suffix8839 = some suffix8859 := by decide +kernel

private theorem ok_root_2_8_3_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.r.r T4_8.l.r T5_3.l.r suffix8859 = some suffix8878 := by decide +kernel

private theorem ok_root_2_8_3_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.r.l T4_8.l.l T5_3.l.l suffix8878 = some suffix8879 := by decide +kernel

private theorem ok_root_2_8_3_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.r.l T4_8.l.l T5_3.l.r suffix8879 = some suffix8880 := by decide +kernel

private theorem ok_root_2_8_3_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.r.l T4_8.l.r T5_3.l.l suffix8880 = some suffix8880 := by decide +kernel

private theorem ok_root_2_8_3_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.r.l T4_8.l.r T5_3.l.r suffix8880 = some suffix8880 := by decide +kernel

private theorem ok_root_2_8_3_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.r.r T4_8.l.l T5_3.l.l suffix8880 = some suffix8881 := by decide +kernel

private theorem ok_root_2_8_3_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.r.r T4_8.l.l T5_3.l.r suffix8881 = some suffix8882 := by decide +kernel

private theorem ok_root_2_8_3_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.r.r T4_8.l.r T5_3.l.l suffix8882 = some suffix8883 := by decide +kernel

private theorem ok_root_2_8_3_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.r.r T4_8.l.r T5_3.l.r suffix8883 = some suffix8883 := by decide +kernel

private theorem ok_root_2_8_3_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.r.l T4_8.l.l T5_3.l.l suffix8883 = some suffix8914 := by decide +kernel

private theorem ok_root_2_8_3_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.r.l T4_8.l.l T5_3.l.r suffix8914 = some suffix8936 := by decide +kernel

private theorem ok_root_2_8_3_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.r.l T4_8.l.r T5_3.l.l suffix8936 = some suffix8937 := by decide +kernel

private theorem ok_root_2_8_3_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.r.l T4_8.l.r T5_3.l.r suffix8937 = some suffix8938 := by decide +kernel

private theorem ok_root_2_8_3_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.r.r T4_8.l.l T5_3.l.l suffix8938 = some suffix8971 := by decide +kernel

private theorem ok_root_2_8_3_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.r.r T4_8.l.l T5_3.l.r suffix8971 = some suffix8994 := by decide +kernel

private theorem ok_root_2_8_3_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.r.r T4_8.l.r T5_3.l.l suffix8994 = some suffix9013 := by decide +kernel

private theorem ok_root_2_8_3_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.r.r T4_8.l.r T5_3.l.r suffix9013 = some suffix9027 := by decide +kernel

private theorem ok_root_2_8_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.r T4_8.l T5_3.l suffix8676 = some suffix9027 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.l T3_2.r T4_8.l T5_3.l suffix8677 = some suffix9027
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8878)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8695)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8689)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8688)
            · exact ok_root_2_8_3_b20_b0
            · exact ok_root_2_8_3_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8690)
            · exact ok_root_2_8_3_b20_b2
            · exact ok_root_2_8_3_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8692)
            · exact ok_root_2_8_3_b20_b4
            · exact ok_root_2_8_3_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8694)
            · exact ok_root_2_8_3_b20_b6
            · exact ok_root_2_8_3_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8728)
            · exact ok_root_2_8_3_b20_b8
            · exact ok_root_2_8_3_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8770)
            · exact ok_root_2_8_3_b20_b10
            · exact ok_root_2_8_3_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8812)
            · exact ok_root_2_8_3_b20_b12
            · exact ok_root_2_8_3_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8859)
            · exact ok_root_2_8_3_b20_b14
            · exact ok_root_2_8_3_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8883)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8879)
            · exact ok_root_2_8_3_b20_b16
            · exact ok_root_2_8_3_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8880)
            · exact ok_root_2_8_3_b20_b18
            · exact ok_root_2_8_3_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8881)
            · exact ok_root_2_8_3_b20_b20
            · exact ok_root_2_8_3_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8883)
            · exact ok_root_2_8_3_b20_b22
            · exact ok_root_2_8_3_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8938)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8914)
            · exact ok_root_2_8_3_b20_b24
            · exact ok_root_2_8_3_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8937)
            · exact ok_root_2_8_3_b20_b26
            · exact ok_root_2_8_3_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8971)
            · exact ok_root_2_8_3_b20_b28
            · exact ok_root_2_8_3_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9013)
            · exact ok_root_2_8_3_b20_b30
            · exact ok_root_2_8_3_b20_b31

private theorem ok_root_2_8_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.r T4_8.l T5_3.r suffix9027 = some suffix9036 := by decide +kernel

private theorem ok_root_2_8_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.r T4_8.r T5_3.l suffix9036 = some suffix9042 := by decide +kernel

private theorem ok_root_2_8_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.r T4_8.r T5_3.r suffix9042 = some suffix9043 := by decide +kernel

private theorem ok_root_2_8_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_11.r T3_2.l T4_8.l T5_3.l suffix9043 = some suffix9112 := by decide +kernel

private theorem ok_root_2_8_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_11.r T3_2.l T4_8.l T5_3.r suffix9112 = some suffix9116 := by decide +kernel

private theorem ok_root_2_8_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_11.r T3_2.l T4_8.r T5_3.l suffix9116 = some suffix9117 := by decide +kernel

private theorem ok_root_2_8_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_11.r T3_2.l T4_8.r T5_3.r suffix9117 = some suffix9118 := by decide +kernel

private theorem ok_root_2_8_3_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.l suffix9119 = some suffix9152 := by decide +kernel

private theorem ok_root_2_8_3_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.r suffix9152 = some suffix9183 := by decide +kernel

private theorem ok_root_2_8_3_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.l suffix9183 = some suffix9206 := by decide +kernel

private theorem ok_root_2_8_3_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.r suffix9206 = some suffix9227 := by decide +kernel

private theorem ok_root_2_8_3_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.l suffix9227 = some suffix9260 := by decide +kernel

private theorem ok_root_2_8_3_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.r suffix9260 = some suffix9293 := by decide +kernel

private theorem ok_root_2_8_3_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.l suffix9293 = some suffix9326 := by decide +kernel

private theorem ok_root_2_8_3_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.r suffix9326 = some suffix9359 := by decide +kernel

private theorem ok_root_2_8_3_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.l suffix9359 = some suffix9390 := by decide +kernel

private theorem ok_root_2_8_3_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.r suffix9390 = some suffix9411 := by decide +kernel

private theorem ok_root_2_8_3_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.l suffix9411 = some suffix9412 := by decide +kernel

private theorem ok_root_2_8_3_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.r suffix9412 = some suffix9413 := by decide +kernel

private theorem ok_root_2_8_3_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.l suffix9413 = some suffix9446 := by decide +kernel

private theorem ok_root_2_8_3_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.r suffix9446 = some suffix9479 := by decide +kernel

private theorem ok_root_2_8_3_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.l suffix9479 = some suffix9512 := by decide +kernel

private theorem ok_root_2_8_3_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.r suffix9512 = some suffix9544 := by decide +kernel

private theorem ok_root_2_8_3_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.l suffix9544 = some suffix9577 := by decide +kernel

private theorem ok_root_2_8_3_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.r suffix9577 = some suffix9610 := by decide +kernel

private theorem ok_root_2_8_3_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.l suffix9610 = some suffix9611 := by decide +kernel

private theorem ok_root_2_8_3_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.r suffix9611 = some suffix9634 := by decide +kernel

private theorem ok_root_2_8_3_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.l suffix9634 = some suffix9667 := by decide +kernel

private theorem ok_root_2_8_3_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.r suffix9667 = some suffix9700 := by decide +kernel

private theorem ok_root_2_8_3_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.l suffix9700 = some suffix9733 := by decide +kernel

private theorem ok_root_2_8_3_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.r suffix9733 = some suffix9766 := by decide +kernel

private theorem ok_root_2_8_3_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.l suffix9766 = some suffix9799 := by decide +kernel

private theorem ok_root_2_8_3_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.r suffix9799 = some suffix9832 := by decide +kernel

private theorem ok_root_2_8_3_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.l suffix9832 = some suffix9833 := by decide +kernel

private theorem ok_root_2_8_3_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.r suffix9833 = some suffix9834 := by decide +kernel

private theorem ok_root_2_8_3_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.l suffix9834 = some suffix9867 := by decide +kernel

private theorem ok_root_2_8_3_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.r suffix9867 = some suffix9900 := by decide +kernel

private theorem ok_root_2_8_3_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.l suffix9900 = some suffix9933 := by decide +kernel

private theorem ok_root_2_8_3_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.r suffix9933 = some suffix9966 := by decide +kernel

private theorem ok_root_2_8_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_11.r T3_2.r T4_8.l T5_3.l suffix9118 = some suffix9966 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_2.r T4_8.l T5_3.l suffix9119 = some suffix9966
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9544)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9359)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9152)
            · exact ok_root_2_8_3_b28_b0
            · exact ok_root_2_8_3_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9206)
            · exact ok_root_2_8_3_b28_b2
            · exact ok_root_2_8_3_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9260)
            · exact ok_root_2_8_3_b28_b4
            · exact ok_root_2_8_3_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9326)
            · exact ok_root_2_8_3_b28_b6
            · exact ok_root_2_8_3_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9413)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9390)
            · exact ok_root_2_8_3_b28_b8
            · exact ok_root_2_8_3_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9412)
            · exact ok_root_2_8_3_b28_b10
            · exact ok_root_2_8_3_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9446)
            · exact ok_root_2_8_3_b28_b12
            · exact ok_root_2_8_3_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9512)
            · exact ok_root_2_8_3_b28_b14
            · exact ok_root_2_8_3_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9766)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9577)
            · exact ok_root_2_8_3_b28_b16
            · exact ok_root_2_8_3_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9611)
            · exact ok_root_2_8_3_b28_b18
            · exact ok_root_2_8_3_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9667)
            · exact ok_root_2_8_3_b28_b20
            · exact ok_root_2_8_3_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9733)
            · exact ok_root_2_8_3_b28_b22
            · exact ok_root_2_8_3_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9834)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9799)
            · exact ok_root_2_8_3_b28_b24
            · exact ok_root_2_8_3_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9833)
            · exact ok_root_2_8_3_b28_b26
            · exact ok_root_2_8_3_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
            · exact ok_root_2_8_3_b28_b28
            · exact ok_root_2_8_3_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9933)
            · exact ok_root_2_8_3_b28_b30
            · exact ok_root_2_8_3_b28_b31

private theorem ok_root_2_8_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_11.r T3_2.r T4_8.l T5_3.r suffix9966 = some suffix9988 := by decide +kernel

private theorem ok_root_2_8_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_11.r T3_2.r T4_8.r T5_3.l suffix9988 = some suffix10006 := by decide +kernel

private theorem ok_root_2_8_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_11.r T3_2.r T4_8.r T5_3.r suffix10006 = some suffix10017 := by decide +kernel

private theorem ok_root_2_8_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_2.v).add T4_8.v).add T5_3.v) T1_10 T2_11 T3_2 T4_8 T5_3 suffix8230 = some suffix10017 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_11 T3_2 T4_8 T5_3 suffix8231 = some suffix10017
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8598)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8252)
            · exact ok_root_2_8_3_b0
            · exact ok_root_2_8_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8254)
            · exact ok_root_2_8_3_b2
            · exact ok_root_2_8_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8366)
            · exact ok_root_2_8_3_b4
            · exact ok_root_2_8_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
            · exact ok_root_2_8_3_b6
            · exact ok_root_2_8_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8374)
            · exact ok_root_2_8_3_b8
            · exact ok_root_2_8_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8375)
            · exact ok_root_2_8_3_b10
            · exact ok_root_2_8_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8584)
            · exact ok_root_2_8_3_b12
            · exact ok_root_2_8_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8596)
            · exact ok_root_2_8_3_b14
            · exact ok_root_2_8_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9043)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8671)
            · exact ok_root_2_8_3_b16
            · exact ok_root_2_8_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8675)
            · exact ok_root_2_8_3_b18
            · exact ok_root_2_8_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9027)
            · exact ok_root_2_8_3_b20
            · exact ok_root_2_8_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9042)
            · exact ok_root_2_8_3_b22
            · exact ok_root_2_8_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9112)
            · exact ok_root_2_8_3_b24
            · exact ok_root_2_8_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9117)
            · exact ok_root_2_8_3_b26
            · exact ok_root_2_8_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9966)
            · exact ok_root_2_8_3_b28
            · exact ok_root_2_8_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10006)
            · exact ok_root_2_8_3_b30
            · exact ok_root_2_8_3_b31

private theorem ok_root_2_8_4 : run_root_2_8 T5_4 suffix10017 = some suffix10021 := by decide +kernel

private theorem ok_root_2_8_5 : run_root_2_8 T5_5 suffix10021 = some suffix10022 := by decide +kernel

private theorem ok_root_2_8_6 : run_root_2_8 T5_6 suffix10022 = some suffix10023 := by decide +kernel

private theorem ok_root_2_8_7 : run_root_2_8 T5_7 suffix10023 = some suffix10023 := by decide +kernel

private theorem ok_root_2_8_8 : run_root_2_8 T5_8 suffix10023 = some suffix10023 := by decide +kernel

private theorem ok_root_2_8_9 : run_root_2_8 T5_9 suffix10023 = some suffix10023 := by decide +kernel

private theorem ok_root_2_8_10 : run_root_2_8 T5_10 suffix10023 = some suffix10023 := by decide +kernel

private theorem ok_root_2_8_11 : run_root_2_8 T5_11 suffix10023 = some suffix10023 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix7601 = some suffix10023 := by
  have h12 : allH [] run_root_2_8 suffix10023 = some suffix10023 := rfl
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

private theorem ok_root_2_9 : run_root_2 T4_9 suffix10023 = some suffix10027 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix10027 = some suffix10027 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix10027 = some suffix10027 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix219 = some suffix10027 := by
  have h12 : allH [] run_root_2 suffix10027 = some suffix10027 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_11.v).add T3_3.v).add v.v) T1_10 T2_11 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix10027 = some suffix10030 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix10030 = some suffix10036 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix10036 = some suffix10056 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix10056 = some suffix10058 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix10058 = some suffix10058 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix10058 = some suffix10058 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix10058 = some suffix10060 := by decide +kernel

private noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_3.v).add T4_7.v).add v.v) T1_10 T2_11 T3_3 T4_7 v

private theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix10060 = some suffix10060 := by decide +kernel

private theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix10060 = some suffix10062 := by decide +kernel

private theorem ok_root_3_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.l T4_7.l T5_2.l suffix10063 = some suffix10063 := by decide +kernel

private theorem ok_root_3_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.l T4_7.l T5_2.r suffix10063 = some suffix10064 := by decide +kernel

private theorem ok_root_3_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.l T4_7.r T5_2.l suffix10064 = some suffix10065 := by decide +kernel

private theorem ok_root_3_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.l T4_7.r T5_2.r suffix10065 = some suffix10070 := by decide +kernel

private theorem ok_root_3_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.r T4_7.l T5_2.l suffix10070 = some suffix10070 := by decide +kernel

private theorem ok_root_3_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.r T4_7.l T5_2.r suffix10070 = some suffix10070 := by decide +kernel

private theorem ok_root_3_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.r T4_7.r T5_2.l suffix10070 = some suffix10070 := by decide +kernel

private theorem ok_root_3_7_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.r T4_7.r T5_2.r suffix10070 = some suffix10070 := by decide +kernel

private theorem ok_root_3_7_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.l T4_7.l T5_2.l suffix10070 = some suffix10071 := by decide +kernel

private theorem ok_root_3_7_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.l T4_7.l T5_2.r suffix10071 = some suffix10072 := by decide +kernel

private theorem ok_root_3_7_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.l T4_7.r T5_2.l suffix10072 = some suffix10073 := by decide +kernel

private theorem ok_root_3_7_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.l T4_7.r T5_2.r suffix10073 = some suffix10087 := by decide +kernel

private theorem ok_root_3_7_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.r T4_7.l T5_2.l suffix10087 = some suffix10087 := by decide +kernel

private theorem ok_root_3_7_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.r T4_7.l T5_2.r suffix10087 = some suffix10087 := by decide +kernel

private theorem ok_root_3_7_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.r T4_7.r T5_2.l suffix10087 = some suffix10087 := by decide +kernel

private theorem ok_root_3_7_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.r T4_7.r T5_2.r suffix10087 = some suffix10088 := by decide +kernel

private theorem ok_root_3_7_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.l T4_7.l T5_2.l suffix10088 = some suffix10089 := by decide +kernel

private theorem ok_root_3_7_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.l T4_7.l T5_2.r suffix10089 = some suffix10090 := by decide +kernel

private theorem ok_root_3_7_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.l T4_7.r T5_2.l suffix10090 = some suffix10091 := by decide +kernel

private theorem ok_root_3_7_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.l T4_7.r T5_2.r suffix10091 = some suffix10101 := by decide +kernel

private theorem ok_root_3_7_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.r T4_7.l T5_2.l suffix10101 = some suffix10101 := by decide +kernel

private theorem ok_root_3_7_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.r T4_7.l T5_2.r suffix10101 = some suffix10101 := by decide +kernel

private theorem ok_root_3_7_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.r T4_7.r T5_2.l suffix10101 = some suffix10101 := by decide +kernel

private theorem ok_root_3_7_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.r T4_7.r T5_2.r suffix10101 = some suffix10101 := by decide +kernel

private theorem ok_root_3_7_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.l T4_7.l T5_2.l suffix10101 = some suffix10106 := by decide +kernel

private theorem ok_root_3_7_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.l T4_7.l T5_2.r suffix10106 = some suffix10116 := by decide +kernel

private theorem ok_root_3_7_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.l T4_7.r T5_2.l suffix10116 = some suffix10130 := by decide +kernel

private theorem ok_root_3_7_2_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_7.r.l T5_2.r.l suffix10131 = some suffix10132 := by decide +kernel

private theorem ok_root_3_7_2_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_7.r.l T5_2.r.r suffix10132 = some suffix10133 := by decide +kernel

private theorem ok_root_3_7_2_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_7.r.r T5_2.r.l suffix10133 = some suffix10134 := by decide +kernel

private theorem ok_root_3_7_2_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_7.r.r T5_2.r.r suffix10134 = some suffix10167 := by decide +kernel

private theorem ok_root_3_7_2_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_7.r.l T5_2.r.l suffix10167 = some suffix10167 := by decide +kernel

private theorem ok_root_3_7_2_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_7.r.l T5_2.r.r suffix10167 = some suffix10168 := by decide +kernel

private theorem ok_root_3_7_2_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_7.r.r T5_2.r.l suffix10168 = some suffix10169 := by decide +kernel

private theorem ok_root_3_7_2_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_7.r.r T5_2.r.r suffix10169 = some suffix10170 := by decide +kernel

private theorem ok_root_3_7_2_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_7.r.l T5_2.r.l suffix10170 = some suffix10171 := by decide +kernel

private theorem ok_root_3_7_2_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_7.r.l T5_2.r.r suffix10171 = some suffix10172 := by decide +kernel

private theorem ok_root_3_7_2_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_7.r.r T5_2.r.l suffix10172 = some suffix10173 := by decide +kernel

private theorem ok_root_3_7_2_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_7.r.r T5_2.r.r suffix10173 = some suffix10206 := by decide +kernel

private theorem ok_root_3_7_2_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_7.r.l T5_2.r.l suffix10206 = some suffix10207 := by decide +kernel

private theorem ok_root_3_7_2_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_7.r.l T5_2.r.r suffix10207 = some suffix10208 := by decide +kernel

private theorem ok_root_3_7_2_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_7.r.r T5_2.r.l suffix10208 = some suffix10209 := by decide +kernel

private theorem ok_root_3_7_2_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_7.r.r T5_2.r.r suffix10209 = some suffix10210 := by decide +kernel

private theorem ok_root_3_7_2_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_7.r.l T5_2.r.l suffix10210 = some suffix10211 := by decide +kernel

private theorem ok_root_3_7_2_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_7.r.l T5_2.r.r suffix10211 = some suffix10212 := by decide +kernel

private theorem ok_root_3_7_2_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_7.r.r T5_2.r.l suffix10212 = some suffix10213 := by decide +kernel

private theorem ok_root_3_7_2_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_7.r.r T5_2.r.r suffix10213 = some suffix10246 := by decide +kernel

private theorem ok_root_3_7_2_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_7.r.l T5_2.r.l suffix10246 = some suffix10247 := by decide +kernel

private theorem ok_root_3_7_2_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_7.r.l T5_2.r.r suffix10247 = some suffix10248 := by decide +kernel

private theorem ok_root_3_7_2_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_7.r.r T5_2.r.l suffix10248 = some suffix10249 := by decide +kernel

private theorem ok_root_3_7_2_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_7.r.r T5_2.r.r suffix10249 = some suffix10250 := by decide +kernel

private theorem ok_root_3_7_2_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_7.r.l T5_2.r.l suffix10250 = some suffix10283 := by decide +kernel

private theorem ok_root_3_7_2_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_7.r.l T5_2.r.r suffix10283 = some suffix10316 := by decide +kernel

private theorem ok_root_3_7_2_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_7.r.r T5_2.r.l suffix10316 = some suffix10349 := by decide +kernel

private theorem ok_root_3_7_2_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_7.r.r T5_2.r.r suffix10349 = some suffix10382 := by decide +kernel

private theorem ok_root_3_7_2_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_7.r.l T5_2.r.l suffix10382 = some suffix10383 := by decide +kernel

private theorem ok_root_3_7_2_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_7.r.l T5_2.r.r suffix10383 = some suffix10384 := by decide +kernel

private theorem ok_root_3_7_2_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_7.r.r T5_2.r.l suffix10384 = some suffix10385 := by decide +kernel

private theorem ok_root_3_7_2_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_7.r.r T5_2.r.r suffix10385 = some suffix10417 := by decide +kernel

private theorem ok_root_3_7_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.l T4_7.r T5_2.r suffix10130 = some suffix10417 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_3.l T4_7.r T5_2.r suffix10131 = some suffix10417
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10210)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10167)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10132)
            · exact ok_root_3_7_2_b27_b0
            · exact ok_root_3_7_2_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10134)
            · exact ok_root_3_7_2_b27_b2
            · exact ok_root_3_7_2_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10167)
            · exact ok_root_3_7_2_b27_b4
            · exact ok_root_3_7_2_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10169)
            · exact ok_root_3_7_2_b27_b6
            · exact ok_root_3_7_2_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10171)
            · exact ok_root_3_7_2_b27_b8
            · exact ok_root_3_7_2_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10173)
            · exact ok_root_3_7_2_b27_b10
            · exact ok_root_3_7_2_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
            · exact ok_root_3_7_2_b27_b12
            · exact ok_root_3_7_2_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10209)
            · exact ok_root_3_7_2_b27_b14
            · exact ok_root_3_7_2_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10211)
            · exact ok_root_3_7_2_b27_b16
            · exact ok_root_3_7_2_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10213)
            · exact ok_root_3_7_2_b27_b18
            · exact ok_root_3_7_2_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10247)
            · exact ok_root_3_7_2_b27_b20
            · exact ok_root_3_7_2_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10249)
            · exact ok_root_3_7_2_b27_b22
            · exact ok_root_3_7_2_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10283)
            · exact ok_root_3_7_2_b27_b24
            · exact ok_root_3_7_2_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10349)
            · exact ok_root_3_7_2_b27_b26
            · exact ok_root_3_7_2_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10383)
            · exact ok_root_3_7_2_b27_b28
            · exact ok_root_3_7_2_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10385)
            · exact ok_root_3_7_2_b27_b30
            · exact ok_root_3_7_2_b27_b31

private theorem ok_root_3_7_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.r T4_7.l T5_2.l suffix10417 = some suffix10417 := by decide +kernel

private theorem ok_root_3_7_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.r T4_7.l T5_2.r suffix10417 = some suffix10417 := by decide +kernel

private theorem ok_root_3_7_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.r T4_7.r T5_2.l suffix10417 = some suffix10418 := by decide +kernel

private theorem ok_root_3_7_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.r T4_7.r T5_2.r suffix10418 = some suffix10419 := by decide +kernel

private theorem ok_root_3_7_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_3.v).add T4_7.v).add T5_2.v) T1_10 T2_11 T3_3 T4_7 T5_2 suffix10062 = some suffix10419 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_11 T3_3 T4_7 T5_2 suffix10063 = some suffix10419
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10088)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10063)
            · exact ok_root_3_7_2_b0
            · exact ok_root_3_7_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10065)
            · exact ok_root_3_7_2_b2
            · exact ok_root_3_7_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
            · exact ok_root_3_7_2_b4
            · exact ok_root_3_7_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
            · exact ok_root_3_7_2_b6
            · exact ok_root_3_7_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10087)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10071)
            · exact ok_root_3_7_2_b8
            · exact ok_root_3_7_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10073)
            · exact ok_root_3_7_2_b10
            · exact ok_root_3_7_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10087)
            · exact ok_root_3_7_2_b12
            · exact ok_root_3_7_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10087)
            · exact ok_root_3_7_2_b14
            · exact ok_root_3_7_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10101)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10089)
            · exact ok_root_3_7_2_b16
            · exact ok_root_3_7_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10091)
            · exact ok_root_3_7_2_b18
            · exact ok_root_3_7_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10101)
            · exact ok_root_3_7_2_b20
            · exact ok_root_3_7_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10101)
            · exact ok_root_3_7_2_b22
            · exact ok_root_3_7_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10417)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
            · exact ok_root_3_7_2_b24
            · exact ok_root_3_7_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10130)
            · exact ok_root_3_7_2_b26
            · exact ok_root_3_7_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10417)
            · exact ok_root_3_7_2_b28
            · exact ok_root_3_7_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10418)
            · exact ok_root_3_7_2_b30
            · exact ok_root_3_7_2_b31

private theorem ok_root_3_7_3 : run_root_3_7 T5_3 suffix10419 = some suffix10634 := by decide +kernel

private theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix10634 = some suffix10635 := by decide +kernel

private theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix10635 = some suffix10635 := by decide +kernel

private theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix10635 = some suffix10635 := by decide +kernel

private theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix10635 = some suffix10635 := by decide +kernel

private theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix10635 = some suffix10635 := by decide +kernel

private theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix10635 = some suffix10635 := by decide +kernel

private theorem ok_root_3_7_10 : run_root_3_7 T5_10 suffix10635 = some suffix10635 := by decide +kernel

private theorem ok_root_3_7_11 : run_root_3_7 T5_11 suffix10635 = some suffix10635 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix10060 = some suffix10635 := by
  have h12 : allH [] run_root_3_7 suffix10635 = some suffix10635 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_3.v).add T4_8.v).add v.v) T1_10 T2_11 T3_3 T4_8 v

private theorem ok_root_3_8_0 : run_root_3_8 T5_0 suffix10635 = some suffix10635 := by decide +kernel

private theorem ok_root_3_8_1 : run_root_3_8 T5_1 suffix10635 = some suffix10636 := by decide +kernel

private theorem ok_root_3_8_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.l T4_8.l T5_2.l suffix10637 = some suffix10638 := by decide +kernel

private theorem ok_root_3_8_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.l T4_8.l T5_2.r suffix10638 = some suffix10642 := by decide +kernel

private theorem ok_root_3_8_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.l T4_8.r T5_2.l suffix10642 = some suffix10642 := by decide +kernel

private theorem ok_root_3_8_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.l T4_8.r T5_2.r suffix10642 = some suffix10643 := by decide +kernel

private theorem ok_root_3_8_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.r T4_8.l T5_2.l suffix10643 = some suffix10643 := by decide +kernel

private theorem ok_root_3_8_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.r T4_8.l T5_2.r suffix10643 = some suffix10643 := by decide +kernel

private theorem ok_root_3_8_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.r T4_8.r T5_2.l suffix10643 = some suffix10643 := by decide +kernel

private theorem ok_root_3_8_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.r T4_8.r T5_2.r suffix10643 = some suffix10643 := by decide +kernel

private theorem ok_root_3_8_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.l T4_8.l T5_2.l suffix10643 = some suffix10644 := by decide +kernel

private theorem ok_root_3_8_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.l T4_8.l T5_2.r suffix10644 = some suffix10660 := by decide +kernel

private theorem ok_root_3_8_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.l T4_8.r T5_2.l suffix10660 = some suffix10660 := by decide +kernel

private theorem ok_root_3_8_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.l T4_8.r T5_2.r suffix10660 = some suffix10661 := by decide +kernel

private theorem ok_root_3_8_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.r T4_8.l T5_2.l suffix10661 = some suffix10661 := by decide +kernel

private theorem ok_root_3_8_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.r T4_8.l T5_2.r suffix10661 = some suffix10662 := by decide +kernel

private theorem ok_root_3_8_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.r T4_8.r T5_2.l suffix10662 = some suffix10662 := by decide +kernel

private theorem ok_root_3_8_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.r T4_8.r T5_2.r suffix10662 = some suffix10663 := by decide +kernel

private theorem ok_root_3_8_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.l T4_8.l T5_2.l suffix10663 = some suffix10664 := by decide +kernel

private theorem ok_root_3_8_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.l T4_8.l T5_2.r suffix10664 = some suffix10678 := by decide +kernel

private theorem ok_root_3_8_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.l T4_8.r T5_2.l suffix10678 = some suffix10678 := by decide +kernel

private theorem ok_root_3_8_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.l T4_8.r T5_2.r suffix10678 = some suffix10679 := by decide +kernel

private theorem ok_root_3_8_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.r T4_8.l T5_2.l suffix10679 = some suffix10679 := by decide +kernel

private theorem ok_root_3_8_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.r T4_8.l T5_2.r suffix10679 = some suffix10680 := by decide +kernel

private theorem ok_root_3_8_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.r T4_8.r T5_2.l suffix10680 = some suffix10680 := by decide +kernel

private theorem ok_root_3_8_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.r T4_8.r T5_2.r suffix10680 = some suffix10680 := by decide +kernel

private theorem ok_root_3_8_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.l T4_8.l T5_2.l suffix10680 = some suffix10688 := by decide +kernel

private theorem ok_root_3_8_2_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_8.l.l T5_2.r.l suffix10689 = some suffix10690 := by decide +kernel

private theorem ok_root_3_8_2_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_8.l.l T5_2.r.r suffix10690 = some suffix10723 := by decide +kernel

private theorem ok_root_3_8_2_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_8.l.r T5_2.r.l suffix10723 = some suffix10724 := by decide +kernel

private theorem ok_root_3_8_2_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_8.l.r T5_2.r.r suffix10724 = some suffix10725 := by decide +kernel

private theorem ok_root_3_8_2_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_8.l.l T5_2.r.l suffix10725 = some suffix10726 := by decide +kernel

private theorem ok_root_3_8_2_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_8.l.l T5_2.r.r suffix10726 = some suffix10727 := by decide +kernel

private theorem ok_root_3_8_2_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_8.l.r T5_2.r.l suffix10727 = some suffix10728 := by decide +kernel

private theorem ok_root_3_8_2_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_8.l.r T5_2.r.r suffix10728 = some suffix10729 := by decide +kernel

private theorem ok_root_3_8_2_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_8.l.l T5_2.r.l suffix10729 = some suffix10730 := by decide +kernel

private theorem ok_root_3_8_2_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_8.l.l T5_2.r.r suffix10730 = some suffix10763 := by decide +kernel

private theorem ok_root_3_8_2_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_8.l.r T5_2.r.l suffix10763 = some suffix10764 := by decide +kernel

private theorem ok_root_3_8_2_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_8.l.r T5_2.r.r suffix10764 = some suffix10796 := by decide +kernel

private theorem ok_root_3_8_2_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_8.l.l T5_2.r.l suffix10796 = some suffix10797 := by decide +kernel

private theorem ok_root_3_8_2_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_8.l.l T5_2.r.r suffix10797 = some suffix10828 := by decide +kernel

private theorem ok_root_3_8_2_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_8.l.r T5_2.r.l suffix10828 = some suffix10829 := by decide +kernel

private theorem ok_root_3_8_2_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_8.l.r T5_2.r.r suffix10829 = some suffix10830 := by decide +kernel

private theorem ok_root_3_8_2_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_8.l.l T5_2.r.l suffix10830 = some suffix10831 := by decide +kernel

private theorem ok_root_3_8_2_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_8.l.l T5_2.r.r suffix10831 = some suffix10864 := by decide +kernel

private theorem ok_root_3_8_2_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_8.l.r T5_2.r.l suffix10864 = some suffix10865 := by decide +kernel

private theorem ok_root_3_8_2_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_8.l.r T5_2.r.r suffix10865 = some suffix10866 := by decide +kernel

private theorem ok_root_3_8_2_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_8.l.l T5_2.r.l suffix10866 = some suffix10867 := by decide +kernel

private theorem ok_root_3_8_2_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_8.l.l T5_2.r.r suffix10867 = some suffix10868 := by decide +kernel

private theorem ok_root_3_8_2_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_8.l.r T5_2.r.l suffix10868 = some suffix10869 := by decide +kernel

private theorem ok_root_3_8_2_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_8.l.r T5_2.r.r suffix10869 = some suffix10870 := by decide +kernel

private theorem ok_root_3_8_2_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_8.l.l T5_2.r.l suffix10870 = some suffix10903 := by decide +kernel

private theorem ok_root_3_8_2_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_8.l.l T5_2.r.r suffix10903 = some suffix10936 := by decide +kernel

private theorem ok_root_3_8_2_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_8.l.r T5_2.r.l suffix10936 = some suffix10937 := by decide +kernel

private theorem ok_root_3_8_2_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_8.l.r T5_2.r.r suffix10937 = some suffix10970 := by decide +kernel

private theorem ok_root_3_8_2_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_8.l.l T5_2.r.l suffix10970 = some suffix10971 := by decide +kernel

private theorem ok_root_3_8_2_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_8.l.l T5_2.r.r suffix10971 = some suffix11004 := by decide +kernel

private theorem ok_root_3_8_2_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_8.l.r T5_2.r.l suffix11004 = some suffix11005 := by decide +kernel

private theorem ok_root_3_8_2_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_8.l.r T5_2.r.r suffix11005 = some suffix11038 := by decide +kernel

private theorem ok_root_3_8_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.l T4_8.l T5_2.r suffix10688 = some suffix11038 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_3.l T4_8.l T5_2.r suffix10689 = some suffix11038
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10830)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10729)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10725)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10690)
            · exact ok_root_3_8_2_b25_b0
            · exact ok_root_3_8_2_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10724)
            · exact ok_root_3_8_2_b25_b2
            · exact ok_root_3_8_2_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10726)
            · exact ok_root_3_8_2_b25_b4
            · exact ok_root_3_8_2_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10728)
            · exact ok_root_3_8_2_b25_b6
            · exact ok_root_3_8_2_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10730)
            · exact ok_root_3_8_2_b25_b8
            · exact ok_root_3_8_2_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10764)
            · exact ok_root_3_8_2_b25_b10
            · exact ok_root_3_8_2_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10797)
            · exact ok_root_3_8_2_b25_b12
            · exact ok_root_3_8_2_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
            · exact ok_root_3_8_2_b25_b14
            · exact ok_root_3_8_2_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10870)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10831)
            · exact ok_root_3_8_2_b25_b16
            · exact ok_root_3_8_2_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10865)
            · exact ok_root_3_8_2_b25_b18
            · exact ok_root_3_8_2_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10867)
            · exact ok_root_3_8_2_b25_b20
            · exact ok_root_3_8_2_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10869)
            · exact ok_root_3_8_2_b25_b22
            · exact ok_root_3_8_2_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10970)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10903)
            · exact ok_root_3_8_2_b25_b24
            · exact ok_root_3_8_2_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10937)
            · exact ok_root_3_8_2_b25_b26
            · exact ok_root_3_8_2_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10971)
            · exact ok_root_3_8_2_b25_b28
            · exact ok_root_3_8_2_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11005)
            · exact ok_root_3_8_2_b25_b30
            · exact ok_root_3_8_2_b25_b31

private theorem ok_root_3_8_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.l T4_8.r T5_2.l suffix11038 = some suffix11039 := by decide +kernel

private theorem ok_root_3_8_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.l T4_8.r T5_2.r suffix11039 = some suffix11051 := by decide +kernel

private theorem ok_root_3_8_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.r T4_8.l T5_2.l suffix11051 = some suffix11052 := by decide +kernel

private theorem ok_root_3_8_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.r T4_8.l T5_2.r suffix11052 = some suffix11064 := by decide +kernel

private theorem ok_root_3_8_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.r T4_8.r T5_2.l suffix11064 = some suffix11064 := by decide +kernel

private theorem ok_root_3_8_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.r T4_8.r T5_2.r suffix11064 = some suffix11065 := by decide +kernel

private theorem ok_root_3_8_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_3.v).add T4_8.v).add T5_2.v) T1_10 T2_11 T3_3 T4_8 T5_2 suffix10636 = some suffix11065 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_11 T3_3 T4_8 T5_2 suffix10637 = some suffix11065
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10663)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10643)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10638)
            · exact ok_root_3_8_2_b0
            · exact ok_root_3_8_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10642)
            · exact ok_root_3_8_2_b2
            · exact ok_root_3_8_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10643)
            · exact ok_root_3_8_2_b4
            · exact ok_root_3_8_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10643)
            · exact ok_root_3_8_2_b6
            · exact ok_root_3_8_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10661)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10644)
            · exact ok_root_3_8_2_b8
            · exact ok_root_3_8_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10660)
            · exact ok_root_3_8_2_b10
            · exact ok_root_3_8_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10661)
            · exact ok_root_3_8_2_b12
            · exact ok_root_3_8_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10662)
            · exact ok_root_3_8_2_b14
            · exact ok_root_3_8_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10680)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10664)
            · exact ok_root_3_8_2_b16
            · exact ok_root_3_8_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10678)
            · exact ok_root_3_8_2_b18
            · exact ok_root_3_8_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10679)
            · exact ok_root_3_8_2_b20
            · exact ok_root_3_8_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10680)
            · exact ok_root_3_8_2_b22
            · exact ok_root_3_8_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11051)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10688)
            · exact ok_root_3_8_2_b24
            · exact ok_root_3_8_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11039)
            · exact ok_root_3_8_2_b26
            · exact ok_root_3_8_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11052)
            · exact ok_root_3_8_2_b28
            · exact ok_root_3_8_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11064)
            · exact ok_root_3_8_2_b30
            · exact ok_root_3_8_2_b31

private theorem ok_root_3_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_11.l T3_3.l T4_8.l T5_3.l suffix11066 = some suffix11072 := by decide +kernel

private theorem ok_root_3_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_11.l T3_3.l T4_8.l T5_3.r suffix11072 = some suffix11073 := by decide +kernel

private theorem ok_root_3_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_11.l T3_3.l T4_8.r T5_3.l suffix11073 = some suffix11074 := by decide +kernel

private theorem ok_root_3_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_11.l T3_3.l T4_8.r T5_3.r suffix11074 = some suffix11075 := by decide +kernel

private theorem ok_root_3_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_11.l T3_3.r T4_8.l T5_3.l suffix11075 = some suffix11075 := by decide +kernel

private theorem ok_root_3_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_11.l T3_3.r T4_8.l T5_3.r suffix11075 = some suffix11075 := by decide +kernel

private theorem ok_root_3_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_11.l T3_3.r T4_8.r T5_3.l suffix11075 = some suffix11075 := by decide +kernel

private theorem ok_root_3_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_11.l T3_3.r T4_8.r T5_3.r suffix11075 = some suffix11075 := by decide +kernel

private theorem ok_root_3_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_11.r T3_3.l T4_8.l T5_3.l suffix11075 = some suffix11199 := by decide +kernel

private theorem ok_root_3_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_11.r T3_3.l T4_8.l T5_3.r suffix11199 = some suffix11205 := by decide +kernel

private theorem ok_root_3_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_11.r T3_3.l T4_8.r T5_3.l suffix11205 = some suffix11214 := by decide +kernel

private theorem ok_root_3_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_11.r T3_3.l T4_8.r T5_3.r suffix11214 = some suffix11215 := by decide +kernel

private theorem ok_root_3_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.l T2_11.r T3_3.r T4_8.l T5_3.l suffix11215 = some suffix11216 := by decide +kernel

private theorem ok_root_3_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.l T2_11.r T3_3.r T4_8.l T5_3.r suffix11216 = some suffix11216 := by decide +kernel

private theorem ok_root_3_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.l T2_11.r T3_3.r T4_8.r T5_3.l suffix11216 = some suffix11217 := by decide +kernel

private theorem ok_root_3_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.l T2_11.r T3_3.r T4_8.r T5_3.r suffix11217 = some suffix11218 := by decide +kernel

private theorem ok_root_3_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_11.l T3_3.l T4_8.l T5_3.l suffix11218 = some suffix11342 := by decide +kernel

private theorem ok_root_3_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_11.l T3_3.l T4_8.l T5_3.r suffix11342 = some suffix11347 := by decide +kernel

private theorem ok_root_3_8_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_11.l T3_3.l T4_8.r T5_3.l suffix11347 = some suffix11356 := by decide +kernel

private theorem ok_root_3_8_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_11.l T3_3.l T4_8.r T5_3.r suffix11356 = some suffix11359 := by decide +kernel

private theorem ok_root_3_8_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_11.l T3_3.r T4_8.l T5_3.l suffix11359 = some suffix11360 := by decide +kernel

private theorem ok_root_3_8_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_11.l T3_3.r T4_8.l T5_3.r suffix11360 = some suffix11360 := by decide +kernel

private theorem ok_root_3_8_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_11.l T3_3.r T4_8.r T5_3.l suffix11360 = some suffix11361 := by decide +kernel

private theorem ok_root_3_8_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_11.l T3_3.r T4_8.r T5_3.r suffix11361 = some suffix11362 := by decide +kernel

private theorem ok_root_3_8_3_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.l suffix11363 = some suffix11396 := by decide +kernel

private theorem ok_root_3_8_3_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.r suffix11396 = some suffix11425 := by decide +kernel

private theorem ok_root_3_8_3_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.l suffix11425 = some suffix11458 := by decide +kernel

private theorem ok_root_3_8_3_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.r suffix11458 = some suffix11491 := by decide +kernel

private theorem ok_root_3_8_3_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.l suffix11491 = some suffix11512 := by decide +kernel

private theorem ok_root_3_8_3_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.r suffix11512 = some suffix11517 := by decide +kernel

private theorem ok_root_3_8_3_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.l suffix11517 = some suffix11540 := by decide +kernel

private theorem ok_root_3_8_3_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.r suffix11540 = some suffix11557 := by decide +kernel

private theorem ok_root_3_8_3_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.l suffix11557 = some suffix11590 := by decide +kernel

private theorem ok_root_3_8_3_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.r suffix11590 = some suffix11621 := by decide +kernel

private theorem ok_root_3_8_3_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.l suffix11621 = some suffix11654 := by decide +kernel

private theorem ok_root_3_8_3_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.r suffix11654 = some suffix11687 := by decide +kernel

private theorem ok_root_3_8_3_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.l suffix11687 = some suffix11718 := by decide +kernel

private theorem ok_root_3_8_3_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.r suffix11718 = some suffix11729 := by decide +kernel

private theorem ok_root_3_8_3_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.l suffix11729 = some suffix11762 := by decide +kernel

private theorem ok_root_3_8_3_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.r suffix11762 = some suffix11793 := by decide +kernel

private theorem ok_root_3_8_3_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.l suffix11793 = some suffix11826 := by decide +kernel

private theorem ok_root_3_8_3_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.r suffix11826 = some suffix11859 := by decide +kernel

private theorem ok_root_3_8_3_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.l suffix11859 = some suffix11892 := by decide +kernel

private theorem ok_root_3_8_3_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.r suffix11892 = some suffix11925 := by decide +kernel

private theorem ok_root_3_8_3_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.l suffix11925 = some suffix11950 := by decide +kernel

private theorem ok_root_3_8_3_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.r suffix11950 = some suffix11951 := by decide +kernel

private theorem ok_root_3_8_3_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.l suffix11951 = some suffix11976 := by decide +kernel

private theorem ok_root_3_8_3_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.r suffix11976 = some suffix12001 := by decide +kernel

private theorem ok_root_3_8_3_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.l suffix12001 = some suffix12034 := by decide +kernel

private theorem ok_root_3_8_3_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.r suffix12034 = some suffix12067 := by decide +kernel

private theorem ok_root_3_8_3_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.l suffix12067 = some suffix12100 := by decide +kernel

private theorem ok_root_3_8_3_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.r suffix12100 = some suffix12133 := by decide +kernel

private theorem ok_root_3_8_3_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.l suffix12133 = some suffix12166 := by decide +kernel

private theorem ok_root_3_8_3_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.r suffix12166 = some suffix12195 := by decide +kernel

private theorem ok_root_3_8_3_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.l suffix12195 = some suffix12228 := by decide +kernel

private theorem ok_root_3_8_3_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.r suffix12228 = some suffix12261 := by decide +kernel

private theorem ok_root_3_8_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_11.r T3_3.l T4_8.l T5_3.l suffix11362 = some suffix12261 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_3.l T4_8.l T5_3.l suffix11363 = some suffix12261
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11793)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11557)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11396)
            · exact ok_root_3_8_3_b24_b0
            · exact ok_root_3_8_3_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11458)
            · exact ok_root_3_8_3_b24_b2
            · exact ok_root_3_8_3_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11512)
            · exact ok_root_3_8_3_b24_b4
            · exact ok_root_3_8_3_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11540)
            · exact ok_root_3_8_3_b24_b6
            · exact ok_root_3_8_3_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11687)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11590)
            · exact ok_root_3_8_3_b24_b8
            · exact ok_root_3_8_3_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11654)
            · exact ok_root_3_8_3_b24_b10
            · exact ok_root_3_8_3_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11718)
            · exact ok_root_3_8_3_b24_b12
            · exact ok_root_3_8_3_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11762)
            · exact ok_root_3_8_3_b24_b14
            · exact ok_root_3_8_3_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12001)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11826)
            · exact ok_root_3_8_3_b24_b16
            · exact ok_root_3_8_3_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11892)
            · exact ok_root_3_8_3_b24_b18
            · exact ok_root_3_8_3_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11950)
            · exact ok_root_3_8_3_b24_b20
            · exact ok_root_3_8_3_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11976)
            · exact ok_root_3_8_3_b24_b22
            · exact ok_root_3_8_3_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12133)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12034)
            · exact ok_root_3_8_3_b24_b24
            · exact ok_root_3_8_3_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12100)
            · exact ok_root_3_8_3_b24_b26
            · exact ok_root_3_8_3_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12166)
            · exact ok_root_3_8_3_b24_b28
            · exact ok_root_3_8_3_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12228)
            · exact ok_root_3_8_3_b24_b30
            · exact ok_root_3_8_3_b24_b31

private theorem ok_root_3_8_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_11.r T3_3.l T4_8.l T5_3.r suffix12261 = some suffix12338 := by decide +kernel

private theorem ok_root_3_8_3_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_8.r.l T5_3.l.l suffix12339 = some suffix12340 := by decide +kernel

private theorem ok_root_3_8_3_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_8.r.l T5_3.l.r suffix12340 = some suffix12359 := by decide +kernel

private theorem ok_root_3_8_3_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_8.r.r T5_3.l.l suffix12359 = some suffix12359 := by decide +kernel

private theorem ok_root_3_8_3_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_8.r.r T5_3.l.r suffix12359 = some suffix12360 := by decide +kernel

private theorem ok_root_3_8_3_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_8.r.l T5_3.l.l suffix12360 = some suffix12361 := by decide +kernel

private theorem ok_root_3_8_3_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_8.r.l T5_3.l.r suffix12361 = some suffix12362 := by decide +kernel

private theorem ok_root_3_8_3_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_8.r.r T5_3.l.l suffix12362 = some suffix12362 := by decide +kernel

private theorem ok_root_3_8_3_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_8.r.r T5_3.l.r suffix12362 = some suffix12363 := by decide +kernel

private theorem ok_root_3_8_3_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_8.r.l T5_3.l.l suffix12363 = some suffix12386 := by decide +kernel

private theorem ok_root_3_8_3_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_8.r.l T5_3.l.r suffix12386 = some suffix12413 := by decide +kernel

private theorem ok_root_3_8_3_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_8.r.r T5_3.l.l suffix12413 = some suffix12414 := by decide +kernel

private theorem ok_root_3_8_3_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_8.r.r T5_3.l.r suffix12414 = some suffix12415 := by decide +kernel

private theorem ok_root_3_8_3_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_8.r.l T5_3.l.l suffix12415 = some suffix12439 := by decide +kernel

private theorem ok_root_3_8_3_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_8.r.l T5_3.l.r suffix12439 = some suffix12468 := by decide +kernel

private theorem ok_root_3_8_3_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_8.r.r T5_3.l.l suffix12468 = some suffix12469 := by decide +kernel

private theorem ok_root_3_8_3_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_8.r.r T5_3.l.r suffix12469 = some suffix12470 := by decide +kernel

private theorem ok_root_3_8_3_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_8.r.l T5_3.l.l suffix12470 = some suffix12471 := by decide +kernel

private theorem ok_root_3_8_3_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_8.r.l T5_3.l.r suffix12471 = some suffix12496 := by decide +kernel

private theorem ok_root_3_8_3_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_8.r.r T5_3.l.l suffix12496 = some suffix12497 := by decide +kernel

private theorem ok_root_3_8_3_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_8.r.r T5_3.l.r suffix12497 = some suffix12498 := by decide +kernel

private theorem ok_root_3_8_3_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_8.r.l T5_3.l.l suffix12498 = some suffix12499 := by decide +kernel

private theorem ok_root_3_8_3_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_8.r.l T5_3.l.r suffix12499 = some suffix12516 := by decide +kernel

private theorem ok_root_3_8_3_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_8.r.r T5_3.l.l suffix12516 = some suffix12517 := by decide +kernel

private theorem ok_root_3_8_3_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_8.r.r T5_3.l.r suffix12517 = some suffix12518 := by decide +kernel

private theorem ok_root_3_8_3_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_8.r.l T5_3.l.l suffix12518 = some suffix12551 := by decide +kernel

private theorem ok_root_3_8_3_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_8.r.l T5_3.l.r suffix12551 = some suffix12584 := by decide +kernel

private theorem ok_root_3_8_3_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_8.r.r T5_3.l.l suffix12584 = some suffix12585 := by decide +kernel

private theorem ok_root_3_8_3_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_8.r.r T5_3.l.r suffix12585 = some suffix12586 := by decide +kernel

private theorem ok_root_3_8_3_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_8.r.l T5_3.l.l suffix12586 = some suffix12619 := by decide +kernel

private theorem ok_root_3_8_3_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_8.r.l T5_3.l.r suffix12619 = some suffix12652 := by decide +kernel

private theorem ok_root_3_8_3_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_8.r.r T5_3.l.l suffix12652 = some suffix12653 := by decide +kernel

private theorem ok_root_3_8_3_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_8.r.r T5_3.l.r suffix12653 = some suffix12654 := by decide +kernel

private theorem ok_root_3_8_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_11.r T3_3.l T4_8.r T5_3.l suffix12338 = some suffix12654 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_3.l T4_8.r T5_3.l suffix12339 = some suffix12654
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12470)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12363)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12340)
            · exact ok_root_3_8_3_b26_b0
            · exact ok_root_3_8_3_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12359)
            · exact ok_root_3_8_3_b26_b2
            · exact ok_root_3_8_3_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12361)
            · exact ok_root_3_8_3_b26_b4
            · exact ok_root_3_8_3_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12362)
            · exact ok_root_3_8_3_b26_b6
            · exact ok_root_3_8_3_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12415)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12386)
            · exact ok_root_3_8_3_b26_b8
            · exact ok_root_3_8_3_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12414)
            · exact ok_root_3_8_3_b26_b10
            · exact ok_root_3_8_3_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12439)
            · exact ok_root_3_8_3_b26_b12
            · exact ok_root_3_8_3_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12469)
            · exact ok_root_3_8_3_b26_b14
            · exact ok_root_3_8_3_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12518)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12498)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12471)
            · exact ok_root_3_8_3_b26_b16
            · exact ok_root_3_8_3_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12497)
            · exact ok_root_3_8_3_b26_b18
            · exact ok_root_3_8_3_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12499)
            · exact ok_root_3_8_3_b26_b20
            · exact ok_root_3_8_3_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12517)
            · exact ok_root_3_8_3_b26_b22
            · exact ok_root_3_8_3_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12586)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12551)
            · exact ok_root_3_8_3_b26_b24
            · exact ok_root_3_8_3_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12585)
            · exact ok_root_3_8_3_b26_b26
            · exact ok_root_3_8_3_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12619)
            · exact ok_root_3_8_3_b26_b28
            · exact ok_root_3_8_3_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12653)
            · exact ok_root_3_8_3_b26_b30
            · exact ok_root_3_8_3_b26_b31

private theorem ok_root_3_8_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_11.r T3_3.l T4_8.r T5_3.r suffix12654 = some suffix12739 := by decide +kernel

private theorem ok_root_3_8_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_10.r T2_11.r T3_3.r T4_8.l T5_3.l suffix12739 = some suffix12776 := by decide +kernel

private theorem ok_root_3_8_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_10.r T2_11.r T3_3.r T4_8.l T5_3.r suffix12776 = some suffix12778 := by decide +kernel

private theorem ok_root_3_8_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_10.r T2_11.r T3_3.r T4_8.r T5_3.l suffix12778 = some suffix12820 := by decide +kernel

private theorem ok_root_3_8_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_10.r T2_11.r T3_3.r T4_8.r T5_3.r suffix12820 = some suffix12831 := by decide +kernel

private theorem ok_root_3_8_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_3.v).add T4_8.v).add T5_3.v) T1_10 T2_11 T3_3 T4_8 T5_3 suffix11065 = some suffix12831 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_11 T3_3 T4_8 T5_3 suffix11066 = some suffix12831
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11218)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11072)
            · exact ok_root_3_8_3_b0
            · exact ok_root_3_8_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11074)
            · exact ok_root_3_8_3_b2
            · exact ok_root_3_8_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
            · exact ok_root_3_8_3_b4
            · exact ok_root_3_8_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
            · exact ok_root_3_8_3_b6
            · exact ok_root_3_8_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11215)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11199)
            · exact ok_root_3_8_3_b8
            · exact ok_root_3_8_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11214)
            · exact ok_root_3_8_3_b10
            · exact ok_root_3_8_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11216)
            · exact ok_root_3_8_3_b12
            · exact ok_root_3_8_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11217)
            · exact ok_root_3_8_3_b14
            · exact ok_root_3_8_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11362)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11359)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11342)
            · exact ok_root_3_8_3_b16
            · exact ok_root_3_8_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11356)
            · exact ok_root_3_8_3_b18
            · exact ok_root_3_8_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11360)
            · exact ok_root_3_8_3_b20
            · exact ok_root_3_8_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11361)
            · exact ok_root_3_8_3_b22
            · exact ok_root_3_8_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12261)
            · exact ok_root_3_8_3_b24
            · exact ok_root_3_8_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12654)
            · exact ok_root_3_8_3_b26
            · exact ok_root_3_8_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12776)
            · exact ok_root_3_8_3_b28
            · exact ok_root_3_8_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12820)
            · exact ok_root_3_8_3_b30
            · exact ok_root_3_8_3_b31

private theorem ok_root_3_8_4 : run_root_3_8 T5_4 suffix12831 = some suffix12837 := by decide +kernel

private theorem ok_root_3_8_5 : run_root_3_8 T5_5 suffix12837 = some suffix12838 := by decide +kernel

private theorem ok_root_3_8_6 : run_root_3_8 T5_6 suffix12838 = some suffix12839 := by decide +kernel

private theorem ok_root_3_8_7 : run_root_3_8 T5_7 suffix12839 = some suffix12840 := by decide +kernel

private theorem ok_root_3_8_8 : run_root_3_8 T5_8 suffix12840 = some suffix12840 := by decide +kernel

private theorem ok_root_3_8_9 : run_root_3_8 T5_9 suffix12840 = some suffix12840 := by decide +kernel

private theorem ok_root_3_8_10 : run_root_3_8 T5_10 suffix12840 = some suffix12840 := by decide +kernel

private theorem ok_root_3_8_11 : run_root_3_8 T5_11 suffix12840 = some suffix12840 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix10635 = some suffix12840 := by
  have h12 : allH [] run_root_3_8 suffix12840 = some suffix12840 := rfl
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

private theorem ok_root_3_9 : run_root_3 T4_9 suffix12840 = some suffix12856 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix12856 = some suffix12858 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix12858 = some suffix12860 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix10027 = some suffix12860 := by
  have h12 : allH [] run_root_3 suffix12860 = some suffix12860 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix12860 = some suffix12914 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix12914 = some suffix12934 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix12934 = some suffix12945 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix12945 = some suffix12951 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix12951 = some suffix12956 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix12956 = some suffix12968 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix12968 = some suffix12993 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12993 = some suffix13007 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_11.v) T1_10 T2_11 L3 L4 L5 suffix0 = some suffix13007 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_11

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_10_11 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_11 L3 L4 L5 hs_10_11 = true := by
  rw [Replay10_11.original]
  exact Replay10_11.checked
#print axioms sub2_10_11
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_10_11 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
