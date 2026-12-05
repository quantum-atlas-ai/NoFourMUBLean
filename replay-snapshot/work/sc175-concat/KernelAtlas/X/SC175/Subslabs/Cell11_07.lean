import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell11_07
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_7.v).add v.v) T1_11 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix22 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix22 = some suffix77 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_7.v).add T3_2.v).add v.v) T1_11 T2_7 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix77 = some suffix77 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix77 = some suffix78 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix78 = some suffix79 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix79 = some suffix81 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix81 = some suffix84 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix84 = some suffix86 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix86 = some suffix114 := by decide +kernel

private noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_2.v).add T4_7.v).add v.v) T1_11 T2_7 T3_2 T4_7 v

private theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix114 = some suffix115 := by decide +kernel

private theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_7_2 : run_root_2_7 T5_2 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_7_3 : run_root_2_7 T5_3 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix115 = some suffix120 := by decide +kernel

private theorem ok_root_2_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.l T3_2.l T4_7.l T5_10.l suffix121 = some suffix128 := by decide +kernel

private theorem ok_root_2_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.l T3_2.l T4_7.l T5_10.r suffix128 = some suffix167 := by decide +kernel

private theorem ok_root_2_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.l T3_2.l T4_7.r T5_10.l suffix167 = some suffix171 := by decide +kernel

private theorem ok_root_2_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.l T3_2.l T4_7.r T5_10.r suffix171 = some suffix213 := by decide +kernel

private theorem ok_root_2_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.l T3_2.r T4_7.l T5_10.l suffix213 = some suffix216 := by decide +kernel

private theorem ok_root_2_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.l T3_2.r T4_7.l T5_10.r suffix216 = some suffix225 := by decide +kernel

private theorem ok_root_2_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.l T3_2.r T4_7.r T5_10.l suffix225 = some suffix226 := by decide +kernel

private theorem ok_root_2_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.l T3_2.r T4_7.r T5_10.r suffix226 = some suffix243 := by decide +kernel

private theorem ok_root_2_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.r T3_2.l T4_7.l T5_10.l suffix243 = some suffix350 := by decide +kernel

private theorem ok_root_2_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.r T3_2.l T4_7.l T5_10.r suffix350 = some suffix588 := by decide +kernel

private theorem ok_root_2_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.r T3_2.l T4_7.r T5_10.l suffix588 = some suffix595 := by decide +kernel

private theorem ok_root_2_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.r T3_2.l T4_7.r T5_10.r suffix595 = some suffix843 := by decide +kernel

private theorem ok_root_2_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.r T3_2.r T4_7.l T5_10.l suffix843 = some suffix982 := by decide +kernel

private theorem ok_root_2_7_10_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.l suffix983 = some suffix984 := by decide +kernel

private theorem ok_root_2_7_10_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.r suffix984 = some suffix985 := by decide +kernel

private theorem ok_root_2_7_10_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.l suffix985 = some suffix1018 := by decide +kernel

private theorem ok_root_2_7_10_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.r suffix1018 = some suffix1050 := by decide +kernel

private theorem ok_root_2_7_10_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.l suffix1050 = some suffix1051 := by decide +kernel

private theorem ok_root_2_7_10_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.r suffix1051 = some suffix1052 := by decide +kernel

private theorem ok_root_2_7_10_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.l suffix1052 = some suffix1053 := by decide +kernel

private theorem ok_root_2_7_10_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.r suffix1053 = some suffix1054 := by decide +kernel

private theorem ok_root_2_7_10_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.l suffix1054 = some suffix1075 := by decide +kernel

private theorem ok_root_2_7_10_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.r suffix1075 = some suffix1076 := by decide +kernel

private theorem ok_root_2_7_10_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.l suffix1076 = some suffix1109 := by decide +kernel

private theorem ok_root_2_7_10_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.r suffix1109 = some suffix1142 := by decide +kernel

private theorem ok_root_2_7_10_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.l suffix1142 = some suffix1143 := by decide +kernel

private theorem ok_root_2_7_10_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.r suffix1143 = some suffix1144 := by decide +kernel

private theorem ok_root_2_7_10_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.l suffix1144 = some suffix1177 := by decide +kernel

private theorem ok_root_2_7_10_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.r suffix1177 = some suffix1209 := by decide +kernel

private theorem ok_root_2_7_10_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.l suffix1209 = some suffix1210 := by decide +kernel

private theorem ok_root_2_7_10_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.r suffix1210 = some suffix1211 := by decide +kernel

private theorem ok_root_2_7_10_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.l suffix1211 = some suffix1221 := by decide +kernel

private theorem ok_root_2_7_10_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.r suffix1221 = some suffix1222 := by decide +kernel

private theorem ok_root_2_7_10_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.l suffix1222 = some suffix1222 := by decide +kernel

private theorem ok_root_2_7_10_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.r suffix1222 = some suffix1222 := by decide +kernel

private theorem ok_root_2_7_10_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.l suffix1222 = some suffix1223 := by decide +kernel

private theorem ok_root_2_7_10_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.r suffix1223 = some suffix1224 := by decide +kernel

private theorem ok_root_2_7_10_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.l suffix1224 = some suffix1225 := by decide +kernel

private theorem ok_root_2_7_10_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.r suffix1225 = some suffix1226 := by decide +kernel

private theorem ok_root_2_7_10_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.l suffix1226 = some suffix1253 := by decide +kernel

private theorem ok_root_2_7_10_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.r suffix1253 = some suffix1278 := by decide +kernel

private theorem ok_root_2_7_10_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.l suffix1278 = some suffix1279 := by decide +kernel

private theorem ok_root_2_7_10_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.r suffix1279 = some suffix1279 := by decide +kernel

private theorem ok_root_2_7_10_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.l suffix1279 = some suffix1299 := by decide +kernel

private theorem ok_root_2_7_10_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.r suffix1299 = some suffix1315 := by decide +kernel

private theorem ok_root_2_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.r T3_2.r T4_7.l T5_10.r suffix982 = some suffix1315 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_7.r T3_2.r T4_7.l T5_10.r suffix983 = some suffix1315
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1054)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
            · exact ok_root_2_7_10_b13_b0
            · exact ok_root_2_7_10_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
            · exact ok_root_2_7_10_b13_b2
            · exact ok_root_2_7_10_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_2_7_10_b13_b4
            · exact ok_root_2_7_10_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
            · exact ok_root_2_7_10_b13_b6
            · exact ok_root_2_7_10_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1075)
            · exact ok_root_2_7_10_b13_b8
            · exact ok_root_2_7_10_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
            · exact ok_root_2_7_10_b13_b10
            · exact ok_root_2_7_10_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
            · exact ok_root_2_7_10_b13_b12
            · exact ok_root_2_7_10_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
            · exact ok_root_2_7_10_b13_b14
            · exact ok_root_2_7_10_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
            · exact ok_root_2_7_10_b13_b16
            · exact ok_root_2_7_10_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
            · exact ok_root_2_7_10_b13_b18
            · exact ok_root_2_7_10_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_2_7_10_b13_b20
            · exact ok_root_2_7_10_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
            · exact ok_root_2_7_10_b13_b22
            · exact ok_root_2_7_10_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1278)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_2_7_10_b13_b24
            · exact ok_root_2_7_10_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1253)
            · exact ok_root_2_7_10_b13_b26
            · exact ok_root_2_7_10_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1279)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1279)
            · exact ok_root_2_7_10_b13_b28
            · exact ok_root_2_7_10_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1299)
            · exact ok_root_2_7_10_b13_b30
            · exact ok_root_2_7_10_b13_b31

private theorem ok_root_2_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.r T3_2.r T4_7.r T5_10.l suffix1315 = some suffix1398 := by decide +kernel

private theorem ok_root_2_7_10_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.l suffix1399 = some suffix1432 := by decide +kernel

private theorem ok_root_2_7_10_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.r suffix1432 = some suffix1465 := by decide +kernel

private theorem ok_root_2_7_10_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.l suffix1465 = some suffix1497 := by decide +kernel

private theorem ok_root_2_7_10_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.r suffix1497 = some suffix1530 := by decide +kernel

private theorem ok_root_2_7_10_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.l suffix1530 = some suffix1562 := by decide +kernel

private theorem ok_root_2_7_10_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.r suffix1562 = some suffix1595 := by decide +kernel

private theorem ok_root_2_7_10_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.l suffix1595 = some suffix1627 := by decide +kernel

private theorem ok_root_2_7_10_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.r suffix1627 = some suffix1660 := by decide +kernel

private theorem ok_root_2_7_10_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.l suffix1660 = some suffix1693 := by decide +kernel

private theorem ok_root_2_7_10_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.r suffix1693 = some suffix1726 := by decide +kernel

private theorem ok_root_2_7_10_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.l suffix1726 = some suffix1757 := by decide +kernel

private theorem ok_root_2_7_10_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.r suffix1757 = some suffix1790 := by decide +kernel

private theorem ok_root_2_7_10_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.l suffix1790 = some suffix1823 := by decide +kernel

private theorem ok_root_2_7_10_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.r suffix1823 = some suffix1856 := by decide +kernel

private theorem ok_root_2_7_10_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.l suffix1856 = some suffix1889 := by decide +kernel

private theorem ok_root_2_7_10_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.r suffix1889 = some suffix1922 := by decide +kernel

private theorem ok_root_2_7_10_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.l suffix1922 = some suffix1941 := by decide +kernel

private theorem ok_root_2_7_10_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.r suffix1941 = some suffix1966 := by decide +kernel

private theorem ok_root_2_7_10_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.l suffix1966 = some suffix1967 := by decide +kernel

private theorem ok_root_2_7_10_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.r suffix1967 = some suffix1968 := by decide +kernel

private theorem ok_root_2_7_10_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.l suffix1968 = some suffix1969 := by decide +kernel

private theorem ok_root_2_7_10_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.r suffix1969 = some suffix1970 := by decide +kernel

private theorem ok_root_2_7_10_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.l suffix1970 = some suffix1971 := by decide +kernel

private theorem ok_root_2_7_10_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.r suffix1971 = some suffix1972 := by decide +kernel

private theorem ok_root_2_7_10_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.l suffix1972 = some suffix2003 := by decide +kernel

private theorem ok_root_2_7_10_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.r suffix2003 = some suffix2036 := by decide +kernel

private theorem ok_root_2_7_10_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.l suffix2036 = some suffix2053 := by decide +kernel

private theorem ok_root_2_7_10_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.r suffix2053 = some suffix2086 := by decide +kernel

private theorem ok_root_2_7_10_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.l suffix2086 = some suffix2118 := by decide +kernel

private theorem ok_root_2_7_10_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.r suffix2118 = some suffix2151 := by decide +kernel

private theorem ok_root_2_7_10_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.l suffix2151 = some suffix2182 := by decide +kernel

private theorem ok_root_2_7_10_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.r suffix2182 = some suffix2215 := by decide +kernel

private theorem ok_root_2_7_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.r T3_2.r T4_7.r T5_10.r suffix1398 = some suffix2215 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_7.r T3_2.r T4_7.r T5_10.r suffix1399 = some suffix2215
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1660)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1530)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1465)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1432)
            · exact ok_root_2_7_10_b15_b0
            · exact ok_root_2_7_10_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1497)
            · exact ok_root_2_7_10_b15_b2
            · exact ok_root_2_7_10_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1562)
            · exact ok_root_2_7_10_b15_b4
            · exact ok_root_2_7_10_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1627)
            · exact ok_root_2_7_10_b15_b6
            · exact ok_root_2_7_10_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1790)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1693)
            · exact ok_root_2_7_10_b15_b8
            · exact ok_root_2_7_10_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_2_7_10_b15_b10
            · exact ok_root_2_7_10_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1823)
            · exact ok_root_2_7_10_b15_b12
            · exact ok_root_2_7_10_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1889)
            · exact ok_root_2_7_10_b15_b14
            · exact ok_root_2_7_10_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1972)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1968)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
            · exact ok_root_2_7_10_b15_b16
            · exact ok_root_2_7_10_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1967)
            · exact ok_root_2_7_10_b15_b18
            · exact ok_root_2_7_10_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1969)
            · exact ok_root_2_7_10_b15_b20
            · exact ok_root_2_7_10_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1971)
            · exact ok_root_2_7_10_b15_b22
            · exact ok_root_2_7_10_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2086)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2003)
            · exact ok_root_2_7_10_b15_b24
            · exact ok_root_2_7_10_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2053)
            · exact ok_root_2_7_10_b15_b26
            · exact ok_root_2_7_10_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
            · exact ok_root_2_7_10_b15_b28
            · exact ok_root_2_7_10_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2182)
            · exact ok_root_2_7_10_b15_b30
            · exact ok_root_2_7_10_b15_b31

private theorem ok_root_2_7_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_7.l T3_2.l T4_7.l T5_10.l suffix2215 = some suffix2215 := by decide +kernel

private theorem ok_root_2_7_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_7.l T3_2.l T4_7.l T5_10.r suffix2215 = some suffix2216 := by decide +kernel

private theorem ok_root_2_7_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_7.l T3_2.l T4_7.r T5_10.l suffix2216 = some suffix2216 := by decide +kernel

private theorem ok_root_2_7_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_7.l T3_2.l T4_7.r T5_10.r suffix2216 = some suffix2217 := by decide +kernel

private theorem ok_root_2_7_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_7.l T3_2.r T4_7.l T5_10.l suffix2217 = some suffix2217 := by decide +kernel

private theorem ok_root_2_7_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_7.l T3_2.r T4_7.l T5_10.r suffix2217 = some suffix2217 := by decide +kernel

private theorem ok_root_2_7_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_7.l T3_2.r T4_7.r T5_10.l suffix2217 = some suffix2217 := by decide +kernel

private theorem ok_root_2_7_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_7.l T3_2.r T4_7.r T5_10.r suffix2217 = some suffix2218 := by decide +kernel

private theorem ok_root_2_7_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_7.r T3_2.l T4_7.l T5_10.l suffix2218 = some suffix2219 := by decide +kernel

private theorem ok_root_2_7_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_7.r T3_2.l T4_7.l T5_10.r suffix2219 = some suffix2222 := by decide +kernel

private theorem ok_root_2_7_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_7.r T3_2.l T4_7.r T5_10.l suffix2222 = some suffix2222 := by decide +kernel

private theorem ok_root_2_7_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_7.r T3_2.l T4_7.r T5_10.r suffix2222 = some suffix2227 := by decide +kernel

private theorem ok_root_2_7_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_7.r T3_2.r T4_7.l T5_10.l suffix2227 = some suffix2229 := by decide +kernel

private theorem ok_root_2_7_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_7.r T3_2.r T4_7.l T5_10.r suffix2229 = some suffix2234 := by decide +kernel

private theorem ok_root_2_7_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_7.r T3_2.r T4_7.r T5_10.l suffix2234 = some suffix2237 := by decide +kernel

private theorem ok_root_2_7_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_7.r T3_2.r T4_7.r T5_10.r suffix2237 = some suffix2250 := by decide +kernel

private theorem ok_root_2_7_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_2.v).add T4_7.v).add T5_10.v) T1_11 T2_7 T3_2 T4_7 T5_10 suffix120 = some suffix2250 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_7 T3_2 T4_7 T5_10 suffix121 = some suffix2250
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2215)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix213)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix128)
            · exact ok_root_2_7_10_b0
            · exact ok_root_2_7_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix171)
            · exact ok_root_2_7_10_b2
            · exact ok_root_2_7_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix216)
            · exact ok_root_2_7_10_b4
            · exact ok_root_2_7_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix226)
            · exact ok_root_2_7_10_b6
            · exact ok_root_2_7_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix843)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix350)
            · exact ok_root_2_7_10_b8
            · exact ok_root_2_7_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
            · exact ok_root_2_7_10_b10
            · exact ok_root_2_7_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
            · exact ok_root_2_7_10_b12
            · exact ok_root_2_7_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
            · exact ok_root_2_7_10_b14
            · exact ok_root_2_7_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2218)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2217)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2215)
            · exact ok_root_2_7_10_b16
            · exact ok_root_2_7_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
            · exact ok_root_2_7_10_b18
            · exact ok_root_2_7_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2217)
            · exact ok_root_2_7_10_b20
            · exact ok_root_2_7_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2217)
            · exact ok_root_2_7_10_b22
            · exact ok_root_2_7_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
            · exact ok_root_2_7_10_b24
            · exact ok_root_2_7_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
            · exact ok_root_2_7_10_b26
            · exact ok_root_2_7_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2229)
            · exact ok_root_2_7_10_b28
            · exact ok_root_2_7_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2237)
            · exact ok_root_2_7_10_b30
            · exact ok_root_2_7_10_b31

private theorem ok_root_2_7_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_2.l T4_7.l T5_11.l suffix2251 = some suffix2254 := by decide +kernel

private theorem ok_root_2_7_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_2.l T4_7.l T5_11.r suffix2254 = some suffix2254 := by decide +kernel

private theorem ok_root_2_7_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_2.l T4_7.r T5_11.l suffix2254 = some suffix2266 := by decide +kernel

private theorem ok_root_2_7_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_2.l T4_7.r T5_11.r suffix2266 = some suffix2267 := by decide +kernel

private theorem ok_root_2_7_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_2.r T4_7.l T5_11.l suffix2267 = some suffix2268 := by decide +kernel

private theorem ok_root_2_7_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_2.r T4_7.l T5_11.r suffix2268 = some suffix2268 := by decide +kernel

private theorem ok_root_2_7_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_2.r T4_7.r T5_11.l suffix2268 = some suffix2281 := by decide +kernel

private theorem ok_root_2_7_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_2.r T4_7.r T5_11.r suffix2281 = some suffix2282 := by decide +kernel

private theorem ok_root_2_7_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_2.l T4_7.l T5_11.l suffix2282 = some suffix2294 := by decide +kernel

private theorem ok_root_2_7_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_2.l T4_7.l T5_11.r suffix2294 = some suffix2295 := by decide +kernel

private theorem ok_root_2_7_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_2.l T4_7.r T5_11.l suffix2295 = some suffix2398 := by decide +kernel

private theorem ok_root_2_7_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_2.l T4_7.r T5_11.r suffix2398 = some suffix2399 := by decide +kernel

private theorem ok_root_2_7_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_2.r T4_7.l T5_11.l suffix2399 = some suffix2412 := by decide +kernel

private theorem ok_root_2_7_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_2.r T4_7.l T5_11.r suffix2412 = some suffix2413 := by decide +kernel

private theorem ok_root_2_7_11_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.l T5_11.l.l suffix2414 = some suffix2447 := by decide +kernel

private theorem ok_root_2_7_11_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.l T5_11.l.r suffix2447 = some suffix2448 := by decide +kernel

private theorem ok_root_2_7_11_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.r T5_11.l.l suffix2448 = some suffix2481 := by decide +kernel

private theorem ok_root_2_7_11_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_7.r.r T5_11.l.r suffix2481 = some suffix2482 := by decide +kernel

private theorem ok_root_2_7_11_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.l T5_11.l.l suffix2482 = some suffix2509 := by decide +kernel

private theorem ok_root_2_7_11_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.l T5_11.l.r suffix2509 = some suffix2510 := by decide +kernel

private theorem ok_root_2_7_11_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.r T5_11.l.l suffix2510 = some suffix2543 := by decide +kernel

private theorem ok_root_2_7_11_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_7.r.r T5_11.l.r suffix2543 = some suffix2544 := by decide +kernel

private theorem ok_root_2_7_11_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.r.l T5_11.l.l suffix2544 = some suffix2577 := by decide +kernel

private theorem ok_root_2_7_11_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.r.l T5_11.l.r suffix2577 = some suffix2578 := by decide +kernel

private theorem ok_root_2_7_11_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.r.r T5_11.l.l suffix2578 = some suffix2611 := by decide +kernel

private theorem ok_root_2_7_11_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_7.r.r T5_11.l.r suffix2611 = some suffix2641 := by decide +kernel

private theorem ok_root_2_7_11_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.r.l T5_11.l.l suffix2641 = some suffix2674 := by decide +kernel

private theorem ok_root_2_7_11_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.r.l T5_11.l.r suffix2674 = some suffix2675 := by decide +kernel

private theorem ok_root_2_7_11_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.r.r T5_11.l.l suffix2675 = some suffix2708 := by decide +kernel

private theorem ok_root_2_7_11_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_7.r.r T5_11.l.r suffix2708 = some suffix2741 := by decide +kernel

private theorem ok_root_2_7_11_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.r.l T5_11.l.l suffix2741 = some suffix2742 := by decide +kernel

private theorem ok_root_2_7_11_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.r.l T5_11.l.r suffix2742 = some suffix2743 := by decide +kernel

private theorem ok_root_2_7_11_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.r.r T5_11.l.l suffix2743 = some suffix2744 := by decide +kernel

private theorem ok_root_2_7_11_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_7.r.r T5_11.l.r suffix2744 = some suffix2745 := by decide +kernel

private theorem ok_root_2_7_11_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.r.l T5_11.l.l suffix2745 = some suffix2746 := by decide +kernel

private theorem ok_root_2_7_11_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.r.l T5_11.l.r suffix2746 = some suffix2747 := by decide +kernel

private theorem ok_root_2_7_11_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.r.r T5_11.l.l suffix2747 = some suffix2748 := by decide +kernel

private theorem ok_root_2_7_11_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_7.r.r T5_11.l.r suffix2748 = some suffix2749 := by decide +kernel

private theorem ok_root_2_7_11_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.r.l T5_11.l.l suffix2749 = some suffix2750 := by decide +kernel

private theorem ok_root_2_7_11_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.r.l T5_11.l.r suffix2750 = some suffix2751 := by decide +kernel

private theorem ok_root_2_7_11_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.r.r T5_11.l.l suffix2751 = some suffix2781 := by decide +kernel

private theorem ok_root_2_7_11_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_7.r.r T5_11.l.r suffix2781 = some suffix2782 := by decide +kernel

private theorem ok_root_2_7_11_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.r.l T5_11.l.l suffix2782 = some suffix2783 := by decide +kernel

private theorem ok_root_2_7_11_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.r.l T5_11.l.r suffix2783 = some suffix2784 := by decide +kernel

private theorem ok_root_2_7_11_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.r.r T5_11.l.l suffix2784 = some suffix2817 := by decide +kernel

private theorem ok_root_2_7_11_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_7.r.r T5_11.l.r suffix2817 = some suffix2818 := by decide +kernel

private theorem ok_root_2_7_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_2.r T4_7.r T5_11.l suffix2413 = some suffix2818 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_7.r T3_2.r T4_7.r T5_11.l suffix2414 = some suffix2818
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2544)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2482)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2447)
            · exact ok_root_2_7_11_b14_b0
            · exact ok_root_2_7_11_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2481)
            · exact ok_root_2_7_11_b14_b2
            · exact ok_root_2_7_11_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
            · exact ok_root_2_7_11_b14_b4
            · exact ok_root_2_7_11_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2543)
            · exact ok_root_2_7_11_b14_b6
            · exact ok_root_2_7_11_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_2_7_11_b14_b8
            · exact ok_root_2_7_11_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
            · exact ok_root_2_7_11_b14_b10
            · exact ok_root_2_7_11_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2674)
            · exact ok_root_2_7_11_b14_b12
            · exact ok_root_2_7_11_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2708)
            · exact ok_root_2_7_11_b14_b14
            · exact ok_root_2_7_11_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2745)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
            · exact ok_root_2_7_11_b14_b16
            · exact ok_root_2_7_11_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
            · exact ok_root_2_7_11_b14_b18
            · exact ok_root_2_7_11_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2746)
            · exact ok_root_2_7_11_b14_b20
            · exact ok_root_2_7_11_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2748)
            · exact ok_root_2_7_11_b14_b22
            · exact ok_root_2_7_11_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2782)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
            · exact ok_root_2_7_11_b14_b24
            · exact ok_root_2_7_11_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2781)
            · exact ok_root_2_7_11_b14_b26
            · exact ok_root_2_7_11_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2783)
            · exact ok_root_2_7_11_b14_b28
            · exact ok_root_2_7_11_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2817)
            · exact ok_root_2_7_11_b14_b30
            · exact ok_root_2_7_11_b14_b31

private theorem ok_root_2_7_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_2.r T4_7.r T5_11.r suffix2818 = some suffix2827 := by decide +kernel

private theorem ok_root_2_7_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_2.l T4_7.l T5_11.l suffix2827 = some suffix2827 := by decide +kernel

private theorem ok_root_2_7_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_2.l T4_7.l T5_11.r suffix2827 = some suffix2827 := by decide +kernel

private theorem ok_root_2_7_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_2.l T4_7.r T5_11.l suffix2827 = some suffix2828 := by decide +kernel

private theorem ok_root_2_7_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_2.l T4_7.r T5_11.r suffix2828 = some suffix2828 := by decide +kernel

private theorem ok_root_2_7_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_2.r T4_7.l T5_11.l suffix2828 = some suffix2828 := by decide +kernel

private theorem ok_root_2_7_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_2.r T4_7.l T5_11.r suffix2828 = some suffix2828 := by decide +kernel

private theorem ok_root_2_7_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_2.r T4_7.r T5_11.l suffix2828 = some suffix2829 := by decide +kernel

private theorem ok_root_2_7_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_2.r T4_7.r T5_11.r suffix2829 = some suffix2829 := by decide +kernel

private theorem ok_root_2_7_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_2.l T4_7.l T5_11.l suffix2829 = some suffix2830 := by decide +kernel

private theorem ok_root_2_7_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_2.l T4_7.l T5_11.r suffix2830 = some suffix2830 := by decide +kernel

private theorem ok_root_2_7_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_2.l T4_7.r T5_11.l suffix2830 = some suffix2831 := by decide +kernel

private theorem ok_root_2_7_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_2.l T4_7.r T5_11.r suffix2831 = some suffix2831 := by decide +kernel

private theorem ok_root_2_7_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_2.r T4_7.l T5_11.l suffix2831 = some suffix2832 := by decide +kernel

private theorem ok_root_2_7_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_2.r T4_7.l T5_11.r suffix2832 = some suffix2832 := by decide +kernel

private theorem ok_root_2_7_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_2.r T4_7.r T5_11.l suffix2832 = some suffix2841 := by decide +kernel

private theorem ok_root_2_7_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_2.r T4_7.r T5_11.r suffix2841 = some suffix2842 := by decide +kernel

private theorem ok_root_2_7_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_2.v).add T4_7.v).add T5_11.v) T1_11 T2_7 T3_2 T4_7 T5_11 suffix2250 = some suffix2842 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_7 T3_2 T4_7 T5_11 suffix2251 = some suffix2842
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2282)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2267)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
            · exact ok_root_2_7_11_b0
            · exact ok_root_2_7_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2266)
            · exact ok_root_2_7_11_b2
            · exact ok_root_2_7_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
            · exact ok_root_2_7_11_b4
            · exact ok_root_2_7_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
            · exact ok_root_2_7_11_b6
            · exact ok_root_2_7_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2294)
            · exact ok_root_2_7_11_b8
            · exact ok_root_2_7_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2398)
            · exact ok_root_2_7_11_b10
            · exact ok_root_2_7_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2412)
            · exact ok_root_2_7_11_b12
            · exact ok_root_2_7_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2818)
            · exact ok_root_2_7_11_b14
            · exact ok_root_2_7_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
            · exact ok_root_2_7_11_b16
            · exact ok_root_2_7_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2828)
            · exact ok_root_2_7_11_b18
            · exact ok_root_2_7_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2828)
            · exact ok_root_2_7_11_b20
            · exact ok_root_2_7_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2829)
            · exact ok_root_2_7_11_b22
            · exact ok_root_2_7_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2831)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2830)
            · exact ok_root_2_7_11_b24
            · exact ok_root_2_7_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2831)
            · exact ok_root_2_7_11_b26
            · exact ok_root_2_7_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
            · exact ok_root_2_7_11_b28
            · exact ok_root_2_7_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
            · exact ok_root_2_7_11_b30
            · exact ok_root_2_7_11_b31

private theorem ok_root_2_7 : run_root_2 T4_7 suffix114 = some suffix2842 := by
  have h12 : allH [] run_root_2_7 suffix2842 = some suffix2842 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_2.v).add T4_8.v).add v.v) T1_11 T2_7 T3_2 T4_8 v

private theorem ok_root_2_8_0 : run_root_2_8 T5_0 suffix2842 = some suffix2844 := by decide +kernel

private theorem ok_root_2_8_1 : run_root_2_8 T5_1 suffix2844 = some suffix2844 := by decide +kernel

private theorem ok_root_2_8_2 : run_root_2_8 T5_2 suffix2844 = some suffix2844 := by decide +kernel

private theorem ok_root_2_8_3 : run_root_2_8 T5_3 suffix2844 = some suffix2844 := by decide +kernel

private theorem ok_root_2_8_4 : run_root_2_8 T5_4 suffix2844 = some suffix2844 := by decide +kernel

private theorem ok_root_2_8_5 : run_root_2_8 T5_5 suffix2844 = some suffix2844 := by decide +kernel

private theorem ok_root_2_8_6 : run_root_2_8 T5_6 suffix2844 = some suffix2844 := by decide +kernel

private theorem ok_root_2_8_7 : run_root_2_8 T5_7 suffix2844 = some suffix2844 := by decide +kernel

private theorem ok_root_2_8_8 : run_root_2_8 T5_8 suffix2844 = some suffix2844 := by decide +kernel

private theorem ok_root_2_8_9 : run_root_2_8 T5_9 suffix2844 = some suffix2845 := by decide +kernel

private theorem ok_root_2_8_10 : run_root_2_8 T5_10 suffix2845 = some suffix2996 := by decide +kernel

private theorem ok_root_2_8_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_2.l T4_8.l T5_11.l suffix2997 = some suffix2998 := by decide +kernel

private theorem ok_root_2_8_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_2.l T4_8.l T5_11.r suffix2998 = some suffix2999 := by decide +kernel

private theorem ok_root_2_8_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_2.l T4_8.r T5_11.l suffix2999 = some suffix2999 := by decide +kernel

private theorem ok_root_2_8_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_2.l T4_8.r T5_11.r suffix2999 = some suffix2999 := by decide +kernel

private theorem ok_root_2_8_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_2.r T4_8.l T5_11.l suffix2999 = some suffix3011 := by decide +kernel

private theorem ok_root_2_8_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_2.r T4_8.l T5_11.r suffix3011 = some suffix3012 := by decide +kernel

private theorem ok_root_2_8_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_2.r T4_8.r T5_11.l suffix3012 = some suffix3013 := by decide +kernel

private theorem ok_root_2_8_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_2.r T4_8.r T5_11.r suffix3013 = some suffix3014 := by decide +kernel

private theorem ok_root_2_8_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_2.l T4_8.l T5_11.l suffix3014 = some suffix3026 := by decide +kernel

private theorem ok_root_2_8_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_2.l T4_8.l T5_11.r suffix3026 = some suffix3027 := by decide +kernel

private theorem ok_root_2_8_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_2.l T4_8.r T5_11.l suffix3027 = some suffix3028 := by decide +kernel

private theorem ok_root_2_8_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_2.l T4_8.r T5_11.r suffix3028 = some suffix3028 := by decide +kernel

private theorem ok_root_2_8_11_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_8.l.l T5_11.l.l suffix3029 = some suffix3062 := by decide +kernel

private theorem ok_root_2_8_11_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_8.l.l T5_11.l.r suffix3062 = some suffix3063 := by decide +kernel

private theorem ok_root_2_8_11_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_8.l.r T5_11.l.l suffix3063 = some suffix3064 := by decide +kernel

private theorem ok_root_2_8_11_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.l T3_2.r.l T4_8.l.r T5_11.l.r suffix3064 = some suffix3065 := by decide +kernel

private theorem ok_root_2_8_11_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_8.l.l T5_11.l.l suffix3065 = some suffix3098 := by decide +kernel

private theorem ok_root_2_8_11_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_8.l.l T5_11.l.r suffix3098 = some suffix3130 := by decide +kernel

private theorem ok_root_2_8_11_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_8.l.r T5_11.l.l suffix3130 = some suffix3131 := by decide +kernel

private theorem ok_root_2_8_11_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.l T3_2.r.r T4_8.l.r T5_11.l.r suffix3131 = some suffix3156 := by decide +kernel

private theorem ok_root_2_8_11_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_8.l.l T5_11.l.l suffix3156 = some suffix3189 := by decide +kernel

private theorem ok_root_2_8_11_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_8.l.l T5_11.l.r suffix3189 = some suffix3220 := by decide +kernel

private theorem ok_root_2_8_11_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_8.l.r T5_11.l.l suffix3220 = some suffix3221 := by decide +kernel

private theorem ok_root_2_8_11_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.r T3_2.r.l T4_8.l.r T5_11.l.r suffix3221 = some suffix3222 := by decide +kernel

private theorem ok_root_2_8_11_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_8.l.l T5_11.l.l suffix3222 = some suffix3255 := by decide +kernel

private theorem ok_root_2_8_11_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_8.l.l T5_11.l.r suffix3255 = some suffix3288 := by decide +kernel

private theorem ok_root_2_8_11_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_8.l.r T5_11.l.l suffix3288 = some suffix3321 := by decide +kernel

private theorem ok_root_2_8_11_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.r T3_2.r.r T4_8.l.r T5_11.l.r suffix3321 = some suffix3354 := by decide +kernel

private theorem ok_root_2_8_11_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_8.l.l T5_11.l.l suffix3354 = some suffix3355 := by decide +kernel

private theorem ok_root_2_8_11_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_8.l.l T5_11.l.r suffix3355 = some suffix3356 := by decide +kernel

private theorem ok_root_2_8_11_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_8.l.r T5_11.l.l suffix3356 = some suffix3357 := by decide +kernel

private theorem ok_root_2_8_11_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.l T3_2.r.l T4_8.l.r T5_11.l.r suffix3357 = some suffix3358 := by decide +kernel

private theorem ok_root_2_8_11_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_8.l.l T5_11.l.l suffix3358 = some suffix3359 := by decide +kernel

private theorem ok_root_2_8_11_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_8.l.l T5_11.l.r suffix3359 = some suffix3360 := by decide +kernel

private theorem ok_root_2_8_11_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_8.l.r T5_11.l.l suffix3360 = some suffix3361 := by decide +kernel

private theorem ok_root_2_8_11_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.l T3_2.r.r T4_8.l.r T5_11.l.r suffix3361 = some suffix3362 := by decide +kernel

private theorem ok_root_2_8_11_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_8.l.l T5_11.l.l suffix3362 = some suffix3363 := by decide +kernel

private theorem ok_root_2_8_11_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_8.l.l T5_11.l.r suffix3363 = some suffix3364 := by decide +kernel

private theorem ok_root_2_8_11_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_8.l.r T5_11.l.l suffix3364 = some suffix3365 := by decide +kernel

private theorem ok_root_2_8_11_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.r T3_2.r.l T4_8.l.r T5_11.l.r suffix3365 = some suffix3366 := by decide +kernel

private theorem ok_root_2_8_11_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_8.l.l T5_11.l.l suffix3366 = some suffix3399 := by decide +kernel

private theorem ok_root_2_8_11_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_8.l.l T5_11.l.r suffix3399 = some suffix3400 := by decide +kernel

private theorem ok_root_2_8_11_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_8.l.r T5_11.l.l suffix3400 = some suffix3401 := by decide +kernel

private theorem ok_root_2_8_11_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.r T3_2.r.r T4_8.l.r T5_11.l.r suffix3401 = some suffix3402 := by decide +kernel

private theorem ok_root_2_8_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_2.r T4_8.l T5_11.l suffix3028 = some suffix3402 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_7.r T3_2.r T4_8.l T5_11.l suffix3029 = some suffix3402
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3354)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3156)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3062)
            · exact ok_root_2_8_11_b12_b0
            · exact ok_root_2_8_11_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3064)
            · exact ok_root_2_8_11_b12_b2
            · exact ok_root_2_8_11_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3098)
            · exact ok_root_2_8_11_b12_b4
            · exact ok_root_2_8_11_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
            · exact ok_root_2_8_11_b12_b6
            · exact ok_root_2_8_11_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3189)
            · exact ok_root_2_8_11_b12_b8
            · exact ok_root_2_8_11_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3221)
            · exact ok_root_2_8_11_b12_b10
            · exact ok_root_2_8_11_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3255)
            · exact ok_root_2_8_11_b12_b12
            · exact ok_root_2_8_11_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3321)
            · exact ok_root_2_8_11_b12_b14
            · exact ok_root_2_8_11_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3362)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3358)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3355)
            · exact ok_root_2_8_11_b12_b16
            · exact ok_root_2_8_11_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3357)
            · exact ok_root_2_8_11_b12_b18
            · exact ok_root_2_8_11_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3359)
            · exact ok_root_2_8_11_b12_b20
            · exact ok_root_2_8_11_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3361)
            · exact ok_root_2_8_11_b12_b22
            · exact ok_root_2_8_11_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3366)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3363)
            · exact ok_root_2_8_11_b12_b24
            · exact ok_root_2_8_11_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3365)
            · exact ok_root_2_8_11_b12_b26
            · exact ok_root_2_8_11_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3399)
            · exact ok_root_2_8_11_b12_b28
            · exact ok_root_2_8_11_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3401)
            · exact ok_root_2_8_11_b12_b30
            · exact ok_root_2_8_11_b12_b31

private theorem ok_root_2_8_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_2.r T4_8.l T5_11.r suffix3402 = some suffix3418 := by decide +kernel

private theorem ok_root_2_8_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_2.r T4_8.r T5_11.l suffix3418 = some suffix3432 := by decide +kernel

private theorem ok_root_2_8_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_2.r T4_8.r T5_11.r suffix3432 = some suffix3436 := by decide +kernel

private theorem ok_root_2_8_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_2.l T4_8.l T5_11.l suffix3436 = some suffix3436 := by decide +kernel

private theorem ok_root_2_8_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_2.l T4_8.l T5_11.r suffix3436 = some suffix3436 := by decide +kernel

private theorem ok_root_2_8_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_2.l T4_8.r T5_11.l suffix3436 = some suffix3436 := by decide +kernel

private theorem ok_root_2_8_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_2.l T4_8.r T5_11.r suffix3436 = some suffix3436 := by decide +kernel

private theorem ok_root_2_8_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_2.r T4_8.l T5_11.l suffix3436 = some suffix3437 := by decide +kernel

private theorem ok_root_2_8_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_2.r T4_8.l T5_11.r suffix3437 = some suffix3437 := by decide +kernel

private theorem ok_root_2_8_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_2.r T4_8.r T5_11.l suffix3437 = some suffix3437 := by decide +kernel

private theorem ok_root_2_8_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_2.r T4_8.r T5_11.r suffix3437 = some suffix3437 := by decide +kernel

private theorem ok_root_2_8_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_2.l T4_8.l T5_11.l suffix3437 = some suffix3438 := by decide +kernel

private theorem ok_root_2_8_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_2.l T4_8.l T5_11.r suffix3438 = some suffix3438 := by decide +kernel

private theorem ok_root_2_8_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_2.l T4_8.r T5_11.l suffix3438 = some suffix3438 := by decide +kernel

private theorem ok_root_2_8_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_2.l T4_8.r T5_11.r suffix3438 = some suffix3438 := by decide +kernel

private theorem ok_root_2_8_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_2.r T4_8.l T5_11.l suffix3438 = some suffix3446 := by decide +kernel

private theorem ok_root_2_8_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_2.r T4_8.l T5_11.r suffix3446 = some suffix3447 := by decide +kernel

private theorem ok_root_2_8_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_2.r T4_8.r T5_11.l suffix3447 = some suffix3448 := by decide +kernel

private theorem ok_root_2_8_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_2.r T4_8.r T5_11.r suffix3448 = some suffix3449 := by decide +kernel

private theorem ok_root_2_8_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_2.v).add T4_8.v).add T5_11.v) T1_11 T2_7 T3_2 T4_8 T5_11 suffix2996 = some suffix3449 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_7 T3_2 T4_8 T5_11 suffix2997 = some suffix3449
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3014)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
            · exact ok_root_2_8_11_b0
            · exact ok_root_2_8_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
            · exact ok_root_2_8_11_b2
            · exact ok_root_2_8_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
            · exact ok_root_2_8_11_b4
            · exact ok_root_2_8_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3013)
            · exact ok_root_2_8_11_b6
            · exact ok_root_2_8_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
            · exact ok_root_2_8_11_b8
            · exact ok_root_2_8_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_2_8_11_b10
            · exact ok_root_2_8_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
            · exact ok_root_2_8_11_b12
            · exact ok_root_2_8_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3432)
            · exact ok_root_2_8_11_b14
            · exact ok_root_2_8_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3437)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
            · exact ok_root_2_8_11_b16
            · exact ok_root_2_8_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
            · exact ok_root_2_8_11_b18
            · exact ok_root_2_8_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3437)
            · exact ok_root_2_8_11_b20
            · exact ok_root_2_8_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3437)
            · exact ok_root_2_8_11_b22
            · exact ok_root_2_8_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
            · exact ok_root_2_8_11_b24
            · exact ok_root_2_8_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
            · exact ok_root_2_8_11_b26
            · exact ok_root_2_8_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3446)
            · exact ok_root_2_8_11_b28
            · exact ok_root_2_8_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3448)
            · exact ok_root_2_8_11_b30
            · exact ok_root_2_8_11_b31

private theorem ok_root_2_8 : run_root_2 T4_8 suffix2842 = some suffix3449 := by
  have h12 : allH [] run_root_2_8 suffix3449 = some suffix3449 := rfl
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

private theorem ok_root_2_9 : run_root_2 T4_9 suffix3449 = some suffix3452 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix3452 = some suffix3452 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix3452 = some suffix3452 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix77 = some suffix3452 := by
  have h12 : allH [] run_root_2 suffix3452 = some suffix3452 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_7.v).add T3_3.v).add v.v) T1_11 T2_7 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix3452 = some suffix3452 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix3452 = some suffix3452 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix3452 = some suffix3452 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix3452 = some suffix3452 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix3452 = some suffix3452 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix3452 = some suffix3452 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix3452 = some suffix3454 := by decide +kernel

private noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_3.v).add T4_7.v).add v.v) T1_11 T2_7 T3_3 T4_7 v

private theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix3454 = some suffix3454 := by decide +kernel

private theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix3454 = some suffix3454 := by decide +kernel

private theorem ok_root_3_7_2 : run_root_3_7 T5_2 suffix3454 = some suffix3454 := by decide +kernel

private theorem ok_root_3_7_3 : run_root_3_7 T5_3 suffix3454 = some suffix3454 := by decide +kernel

private theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix3454 = some suffix3454 := by decide +kernel

private theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix3454 = some suffix3454 := by decide +kernel

private theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix3454 = some suffix3454 := by decide +kernel

private theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix3454 = some suffix3454 := by decide +kernel

private theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix3454 = some suffix3454 := by decide +kernel

private theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix3454 = some suffix3455 := by decide +kernel

private theorem ok_root_3_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.l T3_3.l T4_7.l T5_10.l suffix3456 = some suffix3456 := by decide +kernel

private theorem ok_root_3_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.l T3_3.l T4_7.l T5_10.r suffix3456 = some suffix3456 := by decide +kernel

private theorem ok_root_3_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.l T3_3.l T4_7.r T5_10.l suffix3456 = some suffix3456 := by decide +kernel

private theorem ok_root_3_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.l T3_3.l T4_7.r T5_10.r suffix3456 = some suffix3459 := by decide +kernel

private theorem ok_root_3_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.l T3_3.r T4_7.l T5_10.l suffix3459 = some suffix3459 := by decide +kernel

private theorem ok_root_3_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.l T3_3.r T4_7.l T5_10.r suffix3459 = some suffix3459 := by decide +kernel

private theorem ok_root_3_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.l T3_3.r T4_7.r T5_10.l suffix3459 = some suffix3459 := by decide +kernel

private theorem ok_root_3_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.l T3_3.r T4_7.r T5_10.r suffix3459 = some suffix3459 := by decide +kernel

private theorem ok_root_3_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.r T3_3.l T4_7.l T5_10.l suffix3459 = some suffix3464 := by decide +kernel

private theorem ok_root_3_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.r T3_3.l T4_7.l T5_10.r suffix3464 = some suffix3473 := by decide +kernel

private theorem ok_root_3_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.r T3_3.l T4_7.r T5_10.l suffix3473 = some suffix3483 := by decide +kernel

private theorem ok_root_3_7_10_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.l suffix3484 = some suffix3485 := by decide +kernel

private theorem ok_root_3_7_10_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.r suffix3485 = some suffix3486 := by decide +kernel

private theorem ok_root_3_7_10_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.l suffix3486 = some suffix3487 := by decide +kernel

private theorem ok_root_3_7_10_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.r suffix3487 = some suffix3488 := by decide +kernel

private theorem ok_root_3_7_10_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.l suffix3488 = some suffix3489 := by decide +kernel

private theorem ok_root_3_7_10_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.r suffix3489 = some suffix3490 := by decide +kernel

private theorem ok_root_3_7_10_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.l suffix3490 = some suffix3491 := by decide +kernel

private theorem ok_root_3_7_10_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.r suffix3491 = some suffix3492 := by decide +kernel

private theorem ok_root_3_7_10_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.l suffix3492 = some suffix3525 := by decide +kernel

private theorem ok_root_3_7_10_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.r suffix3525 = some suffix3558 := by decide +kernel

private theorem ok_root_3_7_10_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.l suffix3558 = some suffix3591 := by decide +kernel

private theorem ok_root_3_7_10_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.r suffix3591 = some suffix3624 := by decide +kernel

private theorem ok_root_3_7_10_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.l suffix3624 = some suffix3625 := by decide +kernel

private theorem ok_root_3_7_10_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.r suffix3625 = some suffix3626 := by decide +kernel

private theorem ok_root_3_7_10_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.l suffix3626 = some suffix3627 := by decide +kernel

private theorem ok_root_3_7_10_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.r suffix3627 = some suffix3658 := by decide +kernel

private theorem ok_root_3_7_10_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.l suffix3658 = some suffix3659 := by decide +kernel

private theorem ok_root_3_7_10_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.r suffix3659 = some suffix3660 := by decide +kernel

private theorem ok_root_3_7_10_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.l suffix3660 = some suffix3661 := by decide +kernel

private theorem ok_root_3_7_10_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.r suffix3661 = some suffix3662 := by decide +kernel

private theorem ok_root_3_7_10_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.l suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_7_10_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.r suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_7_10_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.l suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_7_10_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.r suffix3662 = some suffix3662 := by decide +kernel

private theorem ok_root_3_7_10_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.l suffix3662 = some suffix3682 := by decide +kernel

private theorem ok_root_3_7_10_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.r suffix3682 = some suffix3705 := by decide +kernel

private theorem ok_root_3_7_10_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.l suffix3705 = some suffix3728 := by decide +kernel

private theorem ok_root_3_7_10_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.r suffix3728 = some suffix3761 := by decide +kernel

private theorem ok_root_3_7_10_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.l suffix3761 = some suffix3762 := by decide +kernel

private theorem ok_root_3_7_10_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.r suffix3762 = some suffix3763 := by decide +kernel

private theorem ok_root_3_7_10_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.l suffix3763 = some suffix3764 := by decide +kernel

private theorem ok_root_3_7_10_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.r suffix3764 = some suffix3765 := by decide +kernel

private theorem ok_root_3_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.r T3_3.l T4_7.r T5_10.r suffix3483 = some suffix3765 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_7.r T3_3.l T4_7.r T5_10.r suffix3484 = some suffix3765
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3658)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3492)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3488)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3485)
            · exact ok_root_3_7_10_b11_b0
            · exact ok_root_3_7_10_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3487)
            · exact ok_root_3_7_10_b11_b2
            · exact ok_root_3_7_10_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3489)
            · exact ok_root_3_7_10_b11_b4
            · exact ok_root_3_7_10_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3491)
            · exact ok_root_3_7_10_b11_b6
            · exact ok_root_3_7_10_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3624)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3525)
            · exact ok_root_3_7_10_b11_b8
            · exact ok_root_3_7_10_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3591)
            · exact ok_root_3_7_10_b11_b10
            · exact ok_root_3_7_10_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3625)
            · exact ok_root_3_7_10_b11_b12
            · exact ok_root_3_7_10_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_3_7_10_b11_b14
            · exact ok_root_3_7_10_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3659)
            · exact ok_root_3_7_10_b11_b16
            · exact ok_root_3_7_10_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3661)
            · exact ok_root_3_7_10_b11_b18
            · exact ok_root_3_7_10_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
            · exact ok_root_3_7_10_b11_b20
            · exact ok_root_3_7_10_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
            · exact ok_root_3_7_10_b11_b22
            · exact ok_root_3_7_10_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
            · exact ok_root_3_7_10_b11_b24
            · exact ok_root_3_7_10_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
            · exact ok_root_3_7_10_b11_b26
            · exact ok_root_3_7_10_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3762)
            · exact ok_root_3_7_10_b11_b28
            · exact ok_root_3_7_10_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3764)
            · exact ok_root_3_7_10_b11_b30
            · exact ok_root_3_7_10_b11_b31

private theorem ok_root_3_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_7.r T3_3.r T4_7.l T5_10.l suffix3765 = some suffix3765 := by decide +kernel

private theorem ok_root_3_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_7.r T3_3.r T4_7.l T5_10.r suffix3765 = some suffix3765 := by decide +kernel

private theorem ok_root_3_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_7.r T3_3.r T4_7.r T5_10.l suffix3765 = some suffix3766 := by decide +kernel

private theorem ok_root_3_7_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_7.r T3_3.r T4_7.r T5_10.r suffix3766 = some suffix3770 := by decide +kernel

private theorem ok_root_3_7_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_7.l T3_3.l T4_7.l T5_10.l suffix3770 = some suffix3770 := by decide +kernel

private theorem ok_root_3_7_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_7.l T3_3.l T4_7.l T5_10.r suffix3770 = some suffix3770 := by decide +kernel

private theorem ok_root_3_7_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_7.l T3_3.l T4_7.r T5_10.l suffix3770 = some suffix3770 := by decide +kernel

private theorem ok_root_3_7_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_7.l T3_3.l T4_7.r T5_10.r suffix3770 = some suffix3770 := by decide +kernel

private theorem ok_root_3_7_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_7.l T3_3.r T4_7.l T5_10.l suffix3770 = some suffix3770 := by decide +kernel

private theorem ok_root_3_7_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_7.l T3_3.r T4_7.l T5_10.r suffix3770 = some suffix3770 := by decide +kernel

private theorem ok_root_3_7_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_7.l T3_3.r T4_7.r T5_10.l suffix3770 = some suffix3770 := by decide +kernel

private theorem ok_root_3_7_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_7.l T3_3.r T4_7.r T5_10.r suffix3770 = some suffix3770 := by decide +kernel

private theorem ok_root_3_7_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_7.r T3_3.l T4_7.l T5_10.l suffix3770 = some suffix3770 := by decide +kernel

private theorem ok_root_3_7_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_7.r T3_3.l T4_7.l T5_10.r suffix3770 = some suffix3771 := by decide +kernel

private theorem ok_root_3_7_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_7.r T3_3.l T4_7.r T5_10.l suffix3771 = some suffix3772 := by decide +kernel

private theorem ok_root_3_7_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_7.r T3_3.l T4_7.r T5_10.r suffix3772 = some suffix3778 := by decide +kernel

private theorem ok_root_3_7_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_7.r T3_3.r T4_7.l T5_10.l suffix3778 = some suffix3778 := by decide +kernel

private theorem ok_root_3_7_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_7.r T3_3.r T4_7.l T5_10.r suffix3778 = some suffix3778 := by decide +kernel

private theorem ok_root_3_7_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_7.r T3_3.r T4_7.r T5_10.l suffix3778 = some suffix3778 := by decide +kernel

private theorem ok_root_3_7_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_7.r T3_3.r T4_7.r T5_10.r suffix3778 = some suffix3778 := by decide +kernel

private theorem ok_root_3_7_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_3.v).add T4_7.v).add T5_10.v) T1_11 T2_7 T3_3 T4_7 T5_10 suffix3455 = some suffix3778 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_7 T3_3 T4_7 T5_10 suffix3456 = some suffix3778
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3459)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3459)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3456)
            · exact ok_root_3_7_10_b0
            · exact ok_root_3_7_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3456)
            · exact ok_root_3_7_10_b2
            · exact ok_root_3_7_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3459)
            · exact ok_root_3_7_10_b4
            · exact ok_root_3_7_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3459)
            · exact ok_root_3_7_10_b6
            · exact ok_root_3_7_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3464)
            · exact ok_root_3_7_10_b8
            · exact ok_root_3_7_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3483)
            · exact ok_root_3_7_10_b10
            · exact ok_root_3_7_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3765)
            · exact ok_root_3_7_10_b12
            · exact ok_root_3_7_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3766)
            · exact ok_root_3_7_10_b14
            · exact ok_root_3_7_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
            · exact ok_root_3_7_10_b16
            · exact ok_root_3_7_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
            · exact ok_root_3_7_10_b18
            · exact ok_root_3_7_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
            · exact ok_root_3_7_10_b20
            · exact ok_root_3_7_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
            · exact ok_root_3_7_10_b22
            · exact ok_root_3_7_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
            · exact ok_root_3_7_10_b24
            · exact ok_root_3_7_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3772)
            · exact ok_root_3_7_10_b26
            · exact ok_root_3_7_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
            · exact ok_root_3_7_10_b28
            · exact ok_root_3_7_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
            · exact ok_root_3_7_10_b30
            · exact ok_root_3_7_10_b31

private theorem ok_root_3_7_11 : run_root_3_7 T5_11 suffix3778 = some suffix3900 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix3454 = some suffix3900 := by
  have h12 : allH [] run_root_3_7 suffix3900 = some suffix3900 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_3.v).add T4_8.v).add v.v) T1_11 T2_7 T3_3 T4_8 v

private theorem ok_root_3_8_0 : run_root_3_8 T5_0 suffix3900 = some suffix3904 := by decide +kernel

private theorem ok_root_3_8_1 : run_root_3_8 T5_1 suffix3904 = some suffix3904 := by decide +kernel

private theorem ok_root_3_8_2 : run_root_3_8 T5_2 suffix3904 = some suffix3904 := by decide +kernel

private theorem ok_root_3_8_3 : run_root_3_8 T5_3 suffix3904 = some suffix3904 := by decide +kernel

private theorem ok_root_3_8_4 : run_root_3_8 T5_4 suffix3904 = some suffix3904 := by decide +kernel

private theorem ok_root_3_8_5 : run_root_3_8 T5_5 suffix3904 = some suffix3904 := by decide +kernel

private theorem ok_root_3_8_6 : run_root_3_8 T5_6 suffix3904 = some suffix3904 := by decide +kernel

private theorem ok_root_3_8_7 : run_root_3_8 T5_7 suffix3904 = some suffix3904 := by decide +kernel

private theorem ok_root_3_8_8 : run_root_3_8 T5_8 suffix3904 = some suffix3904 := by decide +kernel

private theorem ok_root_3_8_9 : run_root_3_8 T5_9 suffix3904 = some suffix3904 := by decide +kernel

private theorem ok_root_3_8_10 : run_root_3_8 T5_10 suffix3904 = some suffix4112 := by decide +kernel

private theorem ok_root_3_8_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_3.l T4_8.l T5_11.l suffix4113 = some suffix4114 := by decide +kernel

private theorem ok_root_3_8_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_3.l T4_8.l T5_11.r suffix4114 = some suffix4115 := by decide +kernel

private theorem ok_root_3_8_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_3.l T4_8.r T5_11.l suffix4115 = some suffix4116 := by decide +kernel

private theorem ok_root_3_8_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_3.l T4_8.r T5_11.r suffix4116 = some suffix4117 := by decide +kernel

private theorem ok_root_3_8_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_3.r T4_8.l T5_11.l suffix4117 = some suffix4117 := by decide +kernel

private theorem ok_root_3_8_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_3.r T4_8.l T5_11.r suffix4117 = some suffix4117 := by decide +kernel

private theorem ok_root_3_8_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_3.r T4_8.r T5_11.l suffix4117 = some suffix4117 := by decide +kernel

private theorem ok_root_3_8_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_3.r T4_8.r T5_11.r suffix4117 = some suffix4117 := by decide +kernel

private theorem ok_root_3_8_11_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.l suffix4118 = some suffix4119 := by decide +kernel

private theorem ok_root_3_8_11_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.r suffix4119 = some suffix4120 := by decide +kernel

private theorem ok_root_3_8_11_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.l suffix4120 = some suffix4121 := by decide +kernel

private theorem ok_root_3_8_11_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.r suffix4121 = some suffix4122 := by decide +kernel

private theorem ok_root_3_8_11_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.l suffix4122 = some suffix4123 := by decide +kernel

private theorem ok_root_3_8_11_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.r suffix4123 = some suffix4124 := by decide +kernel

private theorem ok_root_3_8_11_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.l suffix4124 = some suffix4125 := by decide +kernel

private theorem ok_root_3_8_11_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.r suffix4125 = some suffix4126 := by decide +kernel

private theorem ok_root_3_8_11_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.l suffix4126 = some suffix4159 := by decide +kernel

private theorem ok_root_3_8_11_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.r suffix4159 = some suffix4192 := by decide +kernel

private theorem ok_root_3_8_11_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.l suffix4192 = some suffix4225 := by decide +kernel

private theorem ok_root_3_8_11_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.r suffix4225 = some suffix4258 := by decide +kernel

private theorem ok_root_3_8_11_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.l suffix4258 = some suffix4291 := by decide +kernel

private theorem ok_root_3_8_11_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.r suffix4291 = some suffix4322 := by decide +kernel

private theorem ok_root_3_8_11_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.l suffix4322 = some suffix4355 := by decide +kernel

private theorem ok_root_3_8_11_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.r suffix4355 = some suffix4388 := by decide +kernel

private theorem ok_root_3_8_11_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.l suffix4388 = some suffix4389 := by decide +kernel

private theorem ok_root_3_8_11_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.r suffix4389 = some suffix4390 := by decide +kernel

private theorem ok_root_3_8_11_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.l suffix4390 = some suffix4391 := by decide +kernel

private theorem ok_root_3_8_11_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.r suffix4391 = some suffix4392 := by decide +kernel

private theorem ok_root_3_8_11_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.l suffix4392 = some suffix4393 := by decide +kernel

private theorem ok_root_3_8_11_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.r suffix4393 = some suffix4393 := by decide +kernel

private theorem ok_root_3_8_11_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.l suffix4393 = some suffix4394 := by decide +kernel

private theorem ok_root_3_8_11_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.r suffix4394 = some suffix4395 := by decide +kernel

private theorem ok_root_3_8_11_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.l suffix4395 = some suffix4428 := by decide +kernel

private theorem ok_root_3_8_11_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.r suffix4428 = some suffix4429 := by decide +kernel

private theorem ok_root_3_8_11_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.l suffix4429 = some suffix4430 := by decide +kernel

private theorem ok_root_3_8_11_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.r suffix4430 = some suffix4431 := by decide +kernel

private theorem ok_root_3_8_11_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.l suffix4431 = some suffix4432 := by decide +kernel

private theorem ok_root_3_8_11_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.r suffix4432 = some suffix4433 := by decide +kernel

private theorem ok_root_3_8_11_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.l suffix4433 = some suffix4434 := by decide +kernel

private theorem ok_root_3_8_11_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.r suffix4434 = some suffix4435 := by decide +kernel

private theorem ok_root_3_8_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_3.l T4_8.l T5_11.l suffix4117 = some suffix4435 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_7.r T3_3.l T4_8.l T5_11.l suffix4118 = some suffix4435
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4388)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4126)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4119)
            · exact ok_root_3_8_11_b8_b0
            · exact ok_root_3_8_11_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4121)
            · exact ok_root_3_8_11_b8_b2
            · exact ok_root_3_8_11_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4123)
            · exact ok_root_3_8_11_b8_b4
            · exact ok_root_3_8_11_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4125)
            · exact ok_root_3_8_11_b8_b6
            · exact ok_root_3_8_11_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
            · exact ok_root_3_8_11_b8_b8
            · exact ok_root_3_8_11_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4225)
            · exact ok_root_3_8_11_b8_b10
            · exact ok_root_3_8_11_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4291)
            · exact ok_root_3_8_11_b8_b12
            · exact ok_root_3_8_11_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4355)
            · exact ok_root_3_8_11_b8_b14
            · exact ok_root_3_8_11_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4395)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4389)
            · exact ok_root_3_8_11_b8_b16
            · exact ok_root_3_8_11_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4391)
            · exact ok_root_3_8_11_b8_b18
            · exact ok_root_3_8_11_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4393)
            · exact ok_root_3_8_11_b8_b20
            · exact ok_root_3_8_11_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4394)
            · exact ok_root_3_8_11_b8_b22
            · exact ok_root_3_8_11_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4428)
            · exact ok_root_3_8_11_b8_b24
            · exact ok_root_3_8_11_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4430)
            · exact ok_root_3_8_11_b8_b26
            · exact ok_root_3_8_11_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4432)
            · exact ok_root_3_8_11_b8_b28
            · exact ok_root_3_8_11_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
            · exact ok_root_3_8_11_b8_b30
            · exact ok_root_3_8_11_b8_b31

private theorem ok_root_3_8_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_3.l T4_8.l T5_11.r suffix4435 = some suffix4479 := by decide +kernel

private theorem ok_root_3_8_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_3.l T4_8.r T5_11.l suffix4479 = some suffix4602 := by decide +kernel

private theorem ok_root_3_8_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_3.l T4_8.r T5_11.r suffix4602 = some suffix4645 := by decide +kernel

private theorem ok_root_3_8_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_3.r T4_8.l T5_11.l suffix4645 = some suffix4658 := by decide +kernel

private theorem ok_root_3_8_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_3.r T4_8.l T5_11.r suffix4658 = some suffix4662 := by decide +kernel

private theorem ok_root_3_8_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_3.r T4_8.r T5_11.l suffix4662 = some suffix4685 := by decide +kernel

private theorem ok_root_3_8_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_3.r T4_8.r T5_11.r suffix4685 = some suffix4692 := by decide +kernel

private theorem ok_root_3_8_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_3.l T4_8.l T5_11.l suffix4692 = some suffix4692 := by decide +kernel

private theorem ok_root_3_8_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_3.l T4_8.l T5_11.r suffix4692 = some suffix4692 := by decide +kernel

private theorem ok_root_3_8_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_3.l T4_8.r T5_11.l suffix4692 = some suffix4692 := by decide +kernel

private theorem ok_root_3_8_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_3.l T4_8.r T5_11.r suffix4692 = some suffix4692 := by decide +kernel

private theorem ok_root_3_8_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_3.r T4_8.l T5_11.l suffix4692 = some suffix4692 := by decide +kernel

private theorem ok_root_3_8_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_3.r T4_8.l T5_11.r suffix4692 = some suffix4692 := by decide +kernel

private theorem ok_root_3_8_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_3.r T4_8.r T5_11.l suffix4692 = some suffix4692 := by decide +kernel

private theorem ok_root_3_8_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_3.r T4_8.r T5_11.r suffix4692 = some suffix4692 := by decide +kernel

private theorem ok_root_3_8_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_3.l T4_8.l T5_11.l suffix4692 = some suffix4701 := by decide +kernel

private theorem ok_root_3_8_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_3.l T4_8.l T5_11.r suffix4701 = some suffix4702 := by decide +kernel

private theorem ok_root_3_8_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_3.l T4_8.r T5_11.l suffix4702 = some suffix4703 := by decide +kernel

private theorem ok_root_3_8_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_3.l T4_8.r T5_11.r suffix4703 = some suffix4704 := by decide +kernel

private theorem ok_root_3_8_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_3.r T4_8.l T5_11.l suffix4704 = some suffix4705 := by decide +kernel

private theorem ok_root_3_8_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_3.r T4_8.l T5_11.r suffix4705 = some suffix4705 := by decide +kernel

private theorem ok_root_3_8_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_3.r T4_8.r T5_11.l suffix4705 = some suffix4706 := by decide +kernel

private theorem ok_root_3_8_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_3.r T4_8.r T5_11.r suffix4706 = some suffix4707 := by decide +kernel

private theorem ok_root_3_8_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_3.v).add T4_8.v).add T5_11.v) T1_11 T2_7 T3_3 T4_8 T5_11 suffix4112 = some suffix4707 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_7 T3_3 T4_8 T5_11 suffix4113 = some suffix4707
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4114)
            · exact ok_root_3_8_11_b0
            · exact ok_root_3_8_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4116)
            · exact ok_root_3_8_11_b2
            · exact ok_root_3_8_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
            · exact ok_root_3_8_11_b4
            · exact ok_root_3_8_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
            · exact ok_root_3_8_11_b6
            · exact ok_root_3_8_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4645)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4435)
            · exact ok_root_3_8_11_b8
            · exact ok_root_3_8_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4602)
            · exact ok_root_3_8_11_b10
            · exact ok_root_3_8_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4658)
            · exact ok_root_3_8_11_b12
            · exact ok_root_3_8_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4685)
            · exact ok_root_3_8_11_b14
            · exact ok_root_3_8_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
            · exact ok_root_3_8_11_b16
            · exact ok_root_3_8_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
            · exact ok_root_3_8_11_b18
            · exact ok_root_3_8_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
            · exact ok_root_3_8_11_b20
            · exact ok_root_3_8_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
            · exact ok_root_3_8_11_b22
            · exact ok_root_3_8_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4704)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4701)
            · exact ok_root_3_8_11_b24
            · exact ok_root_3_8_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4703)
            · exact ok_root_3_8_11_b26
            · exact ok_root_3_8_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4705)
            · exact ok_root_3_8_11_b28
            · exact ok_root_3_8_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4706)
            · exact ok_root_3_8_11_b30
            · exact ok_root_3_8_11_b31

private theorem ok_root_3_8 : run_root_3 T4_8 suffix3900 = some suffix4707 := by
  have h12 : allH [] run_root_3_8 suffix4707 = some suffix4707 := rfl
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

private theorem ok_root_3_9 : run_root_3 T4_9 suffix4707 = some suffix4715 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix4715 = some suffix4715 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix4715 = some suffix4715 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix3452 = some suffix4715 := by
  have h12 : allH [] run_root_3 suffix4715 = some suffix4715 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix4715 = some suffix4726 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix4726 = some suffix4731 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4731 = some suffix4755 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4755 = some suffix4919 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4919 = some suffix4966 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4966 = some suffix4995 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4995 = some suffix5088 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix5088 = some suffix5107 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_7.v) T1_11 T2_7 L3 L4 L5 suffix0 = some suffix5107 := by
  have h12 : allH [] run_root suffix5107 = some suffix5107 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_07

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_11_7 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_7 L3 L4 L5 hs_11_7 = true := by
  rw [Replay11_07.original]
  exact Replay11_07.checked
#print axioms sub2_11_7
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_11_7 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
