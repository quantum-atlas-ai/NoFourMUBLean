import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell04_01
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_1.v).add v.v) T1_4 T2_1 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix19 = some suffix162 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_1.v).add T3_2.v).add v.v) T1_4 T2_1 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix162 = some suffix162 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix162 = some suffix162 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix162 = some suffix164 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix164 = some suffix166 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix166 = some suffix166 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix166 = some suffix169 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix169 = some suffix196 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix196 = some suffix216 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix216 = some suffix280 := by decide +kernel

private noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_1.v).add T3_2.v).add T4_9.v).add v.v) T1_4 T2_1 T3_2 T4_9 v

private theorem ok_root_2_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_1.l T3_2.l T4_9.l T5_0.l suffix281 = some suffix284 := by decide +kernel

private theorem ok_root_2_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_1.l T3_2.l T4_9.l T5_0.r suffix284 = some suffix285 := by decide +kernel

private theorem ok_root_2_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_1.l T3_2.l T4_9.r T5_0.l suffix285 = some suffix285 := by decide +kernel

private theorem ok_root_2_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_1.l T3_2.l T4_9.r T5_0.r suffix285 = some suffix285 := by decide +kernel

private theorem ok_root_2_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_1.l T3_2.r T4_9.l T5_0.l suffix285 = some suffix286 := by decide +kernel

private theorem ok_root_2_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_1.l T3_2.r T4_9.l T5_0.r suffix286 = some suffix286 := by decide +kernel

private theorem ok_root_2_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_1.l T3_2.r T4_9.r T5_0.l suffix286 = some suffix286 := by decide +kernel

private theorem ok_root_2_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_1.l T3_2.r T4_9.r T5_0.r suffix286 = some suffix286 := by decide +kernel

private theorem ok_root_2_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_1.r T3_2.l T4_9.l T5_0.l suffix286 = some suffix303 := by decide +kernel

private theorem ok_root_2_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_1.r T3_2.l T4_9.l T5_0.r suffix303 = some suffix308 := by decide +kernel

private theorem ok_root_2_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_1.r T3_2.l T4_9.r T5_0.l suffix308 = some suffix309 := by decide +kernel

private theorem ok_root_2_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_1.r T3_2.l T4_9.r T5_0.r suffix309 = some suffix310 := by decide +kernel

private theorem ok_root_2_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_1.r T3_2.r T4_9.l T5_0.l suffix310 = some suffix317 := by decide +kernel

private theorem ok_root_2_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_1.r T3_2.r T4_9.l T5_0.r suffix317 = some suffix318 := by decide +kernel

private theorem ok_root_2_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_1.r T3_2.r T4_9.r T5_0.l suffix318 = some suffix319 := by decide +kernel

private theorem ok_root_2_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_1.r T3_2.r T4_9.r T5_0.r suffix319 = some suffix320 := by decide +kernel

private theorem ok_root_2_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_1.l T3_2.l T4_9.l T5_0.l suffix320 = some suffix337 := by decide +kernel

private theorem ok_root_2_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_1.l T3_2.l T4_9.l T5_0.r suffix337 = some suffix338 := by decide +kernel

private theorem ok_root_2_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_1.l T3_2.l T4_9.r T5_0.l suffix338 = some suffix339 := by decide +kernel

private theorem ok_root_2_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_1.l T3_2.l T4_9.r T5_0.r suffix339 = some suffix340 := by decide +kernel

private theorem ok_root_2_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_1.l T3_2.r T4_9.l T5_0.l suffix340 = some suffix341 := by decide +kernel

private theorem ok_root_2_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_1.l T3_2.r T4_9.l T5_0.r suffix341 = some suffix342 := by decide +kernel

private theorem ok_root_2_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_1.l T3_2.r T4_9.r T5_0.l suffix342 = some suffix343 := by decide +kernel

private theorem ok_root_2_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_1.l T3_2.r T4_9.r T5_0.r suffix343 = some suffix344 := by decide +kernel

private theorem ok_root_2_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_1.r T3_2.l T4_9.l T5_0.l suffix344 = some suffix588 := by decide +kernel

private theorem ok_root_2_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_1.r T3_2.l T4_9.l T5_0.r suffix588 = some suffix685 := by decide +kernel

private theorem ok_root_2_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_1.r T3_2.l T4_9.r T5_0.l suffix685 = some suffix770 := by decide +kernel

private theorem ok_root_2_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_1.r T3_2.l T4_9.r T5_0.r suffix770 = some suffix806 := by decide +kernel

private theorem ok_root_2_9_0_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.l suffix807 = some suffix808 := by decide +kernel

private theorem ok_root_2_9_0_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.r suffix808 = some suffix809 := by decide +kernel

private theorem ok_root_2_9_0_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.l suffix809 = some suffix810 := by decide +kernel

private theorem ok_root_2_9_0_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.r suffix810 = some suffix811 := by decide +kernel

private theorem ok_root_2_9_0_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.l suffix811 = some suffix812 := by decide +kernel

private theorem ok_root_2_9_0_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.r suffix812 = some suffix813 := by decide +kernel

private theorem ok_root_2_9_0_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.l suffix813 = some suffix814 := by decide +kernel

private theorem ok_root_2_9_0_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.r suffix814 = some suffix815 := by decide +kernel

private theorem ok_root_2_9_0_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.l suffix815 = some suffix835 := by decide +kernel

private theorem ok_root_2_9_0_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.r suffix835 = some suffix866 := by decide +kernel

private theorem ok_root_2_9_0_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.l suffix866 = some suffix888 := by decide +kernel

private theorem ok_root_2_9_0_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.r suffix888 = some suffix921 := by decide +kernel

private theorem ok_root_2_9_0_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.l suffix921 = some suffix922 := by decide +kernel

private theorem ok_root_2_9_0_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.r suffix922 = some suffix930 := by decide +kernel

private theorem ok_root_2_9_0_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.l suffix930 = some suffix931 := by decide +kernel

private theorem ok_root_2_9_0_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.r suffix931 = some suffix945 := by decide +kernel

private theorem ok_root_2_9_0_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.l suffix945 = some suffix958 := by decide +kernel

private theorem ok_root_2_9_0_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.r suffix958 = some suffix972 := by decide +kernel

private theorem ok_root_2_9_0_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.l suffix972 = some suffix1001 := by decide +kernel

private theorem ok_root_2_9_0_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.r suffix1001 = some suffix1031 := by decide +kernel

private theorem ok_root_2_9_0_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.l suffix1031 = some suffix1032 := by decide +kernel

private theorem ok_root_2_9_0_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.r suffix1032 = some suffix1033 := by decide +kernel

private theorem ok_root_2_9_0_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.l suffix1033 = some suffix1040 := by decide +kernel

private theorem ok_root_2_9_0_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.r suffix1040 = some suffix1053 := by decide +kernel

private theorem ok_root_2_9_0_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.l suffix1053 = some suffix1082 := by decide +kernel

private theorem ok_root_2_9_0_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.r suffix1082 = some suffix1115 := by decide +kernel

private theorem ok_root_2_9_0_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.l suffix1115 = some suffix1148 := by decide +kernel

private theorem ok_root_2_9_0_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.r suffix1148 = some suffix1181 := by decide +kernel

private theorem ok_root_2_9_0_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.l suffix1181 = some suffix1188 := by decide +kernel

private theorem ok_root_2_9_0_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.r suffix1188 = some suffix1212 := by decide +kernel

private theorem ok_root_2_9_0_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.l suffix1212 = some suffix1237 := by decide +kernel

private theorem ok_root_2_9_0_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.r suffix1237 = some suffix1270 := by decide +kernel

private theorem ok_root_2_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_1.r T3_2.r T4_9.l T5_0.l suffix806 = some suffix1270 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.r T3_2.r T4_9.l T5_0.l suffix807 = some suffix1270
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix945)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix808)
            · exact ok_root_2_9_0_b28_b0
            · exact ok_root_2_9_0_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_2_9_0_b28_b2
            · exact ok_root_2_9_0_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_2_9_0_b28_b4
            · exact ok_root_2_9_0_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
            · exact ok_root_2_9_0_b28_b6
            · exact ok_root_2_9_0_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix921)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
            · exact ok_root_2_9_0_b28_b8
            · exact ok_root_2_9_0_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix888)
            · exact ok_root_2_9_0_b28_b10
            · exact ok_root_2_9_0_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix922)
            · exact ok_root_2_9_0_b28_b12
            · exact ok_root_2_9_0_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix931)
            · exact ok_root_2_9_0_b28_b14
            · exact ok_root_2_9_0_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix958)
            · exact ok_root_2_9_0_b28_b16
            · exact ok_root_2_9_0_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
            · exact ok_root_2_9_0_b28_b18
            · exact ok_root_2_9_0_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
            · exact ok_root_2_9_0_b28_b20
            · exact ok_root_2_9_0_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1040)
            · exact ok_root_2_9_0_b28_b22
            · exact ok_root_2_9_0_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1082)
            · exact ok_root_2_9_0_b28_b24
            · exact ok_root_2_9_0_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1148)
            · exact ok_root_2_9_0_b28_b26
            · exact ok_root_2_9_0_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_2_9_0_b28_b28
            · exact ok_root_2_9_0_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
            · exact ok_root_2_9_0_b28_b30
            · exact ok_root_2_9_0_b28_b31

private theorem ok_root_2_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_1.r T3_2.r T4_9.l T5_0.r suffix1270 = some suffix1423 := by decide +kernel

private theorem ok_root_2_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_1.r T3_2.r T4_9.r T5_0.l suffix1423 = some suffix1551 := by decide +kernel

private theorem ok_root_2_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_1.r T3_2.r T4_9.r T5_0.r suffix1551 = some suffix1632 := by decide +kernel

private theorem ok_root_2_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_1.v).add T3_2.v).add T4_9.v).add T5_0.v) T1_4 T2_1 T3_2 T4_9 T5_0 suffix280 = some suffix1632 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_1 T3_2 T4_9 T5_0 suffix281 = some suffix1632
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix320)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix284)
            · exact ok_root_2_9_0_b0
            · exact ok_root_2_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
            · exact ok_root_2_9_0_b2
            · exact ok_root_2_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
            · exact ok_root_2_9_0_b4
            · exact ok_root_2_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
            · exact ok_root_2_9_0_b6
            · exact ok_root_2_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix310)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix303)
            · exact ok_root_2_9_0_b8
            · exact ok_root_2_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix309)
            · exact ok_root_2_9_0_b10
            · exact ok_root_2_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix317)
            · exact ok_root_2_9_0_b12
            · exact ok_root_2_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix319)
            · exact ok_root_2_9_0_b14
            · exact ok_root_2_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix337)
            · exact ok_root_2_9_0_b16
            · exact ok_root_2_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix339)
            · exact ok_root_2_9_0_b18
            · exact ok_root_2_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix341)
            · exact ok_root_2_9_0_b20
            · exact ok_root_2_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
            · exact ok_root_2_9_0_b22
            · exact ok_root_2_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
            · exact ok_root_2_9_0_b24
            · exact ok_root_2_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix770)
            · exact ok_root_2_9_0_b26
            · exact ok_root_2_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
            · exact ok_root_2_9_0_b28
            · exact ok_root_2_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
            · exact ok_root_2_9_0_b30
            · exact ok_root_2_9_0_b31

private theorem ok_root_2_9_1 : run_root_2_9 T5_1 suffix1632 = some suffix1636 := by decide +kernel

private theorem ok_root_2_9_2 : run_root_2_9 T5_2 suffix1636 = some suffix1636 := by decide +kernel

private theorem ok_root_2_9_3 : run_root_2_9 T5_3 suffix1636 = some suffix1636 := by decide +kernel

private theorem ok_root_2_9_4 : run_root_2_9 T5_4 suffix1636 = some suffix1636 := by decide +kernel

private theorem ok_root_2_9_5 : run_root_2_9 T5_5 suffix1636 = some suffix1636 := by decide +kernel

private theorem ok_root_2_9_6 : run_root_2_9 T5_6 suffix1636 = some suffix1636 := by decide +kernel

private theorem ok_root_2_9_7 : run_root_2_9 T5_7 suffix1636 = some suffix1636 := by decide +kernel

private theorem ok_root_2_9_8 : run_root_2_9 T5_8 suffix1636 = some suffix1636 := by decide +kernel

private theorem ok_root_2_9_9 : run_root_2_9 T5_9 suffix1636 = some suffix1637 := by decide +kernel

private theorem ok_root_2_9_10 : run_root_2_9 T5_10 suffix1637 = some suffix1638 := by decide +kernel

private theorem ok_root_2_9_11 : run_root_2_9 T5_11 suffix1638 = some suffix1709 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix280 = some suffix1709 := by
  have h12 : allH [] run_root_2_9 suffix1709 = some suffix1709 := rfl
  have h11 := prepend (f := run_root_2_9) ok_root_2_9_11 h12
  have h10 := prepend (f := run_root_2_9) ok_root_2_9_10 h11
  have h9 := prepend (f := run_root_2_9) ok_root_2_9_9 h10
  have h8 := prepend (f := run_root_2_9) ok_root_2_9_8 h9
  have h7 := prepend (f := run_root_2_9) ok_root_2_9_7 h8
  have h6 := prepend (f := run_root_2_9) ok_root_2_9_6 h7
  have h5 := prepend (f := run_root_2_9) ok_root_2_9_5 h6
  have h4 := prepend (f := run_root_2_9) ok_root_2_9_4 h5
  have h3 := prepend (f := run_root_2_9) ok_root_2_9_3 h4
  have h2 := prepend (f := run_root_2_9) ok_root_2_9_2 h3
  have h1 := prepend (f := run_root_2_9) ok_root_2_9_1 h2
  have h0 := prepend (f := run_root_2_9) ok_root_2_9_0 h1
  exact h0

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1709 = some suffix1714 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1714 = some suffix1714 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix162 = some suffix1714 := by
  have h12 : allH [] run_root_2 suffix1714 = some suffix1714 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_1.v).add T3_3.v).add v.v) T1_4 T2_1 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1714 = some suffix1714 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1714 = some suffix1718 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1718 = some suffix1850 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix1850 = some suffix1995 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix1995 = some suffix1997 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix1997 = some suffix1997 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix1997 = some suffix1999 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix1999 = some suffix2001 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix2001 = some suffix2004 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix2004 = some suffix2087 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix2087 = some suffix2089 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix2089 = some suffix2089 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1714 = some suffix2089 := by
  have h12 : allH [] run_root_3 suffix2089 = some suffix2089 := rfl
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

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_1.v).add T3_4.v).add v.v) T1_4 T2_1 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix2089 = some suffix2091 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix2091 = some suffix2095 := by decide +kernel

private noncomputable def run_root_4_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_1.v).add T3_4.v).add T4_2.v).add v.v) T1_4 T2_1 T3_4 T4_2 v

private theorem ok_root_4_2_0 : run_root_4_2 T5_0 suffix2095 = some suffix2095 := by decide +kernel

private theorem ok_root_4_2_1 : run_root_4_2 T5_1 suffix2095 = some suffix2095 := by decide +kernel

private theorem ok_root_4_2_2 : run_root_4_2 T5_2 suffix2095 = some suffix2095 := by decide +kernel

private theorem ok_root_4_2_3 : run_root_4_2 T5_3 suffix2095 = some suffix2095 := by decide +kernel

private theorem ok_root_4_2_4 : run_root_4_2 T5_4 suffix2095 = some suffix2095 := by decide +kernel

private theorem ok_root_4_2_5 : run_root_4_2 T5_5 suffix2095 = some suffix2095 := by decide +kernel

private theorem ok_root_4_2_6 : run_root_4_2 T5_6 suffix2095 = some suffix2095 := by decide +kernel

private theorem ok_root_4_2_7 : run_root_4_2 T5_7 suffix2095 = some suffix2095 := by decide +kernel

private theorem ok_root_4_2_8 : run_root_4_2 T5_8 suffix2095 = some suffix2095 := by decide +kernel

private theorem ok_root_4_2_9 : run_root_4_2 T5_9 suffix2095 = some suffix2147 := by decide +kernel

private theorem ok_root_4_2_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.l T4_2.l T5_10.l suffix2148 = some suffix2164 := by decide +kernel

private theorem ok_root_4_2_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.l T4_2.l T5_10.r suffix2164 = some suffix2169 := by decide +kernel

private theorem ok_root_4_2_10_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.l.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.l suffix2170 = some suffix2171 := by decide +kernel

private theorem ok_root_4_2_10_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.l.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.r suffix2171 = some suffix2172 := by decide +kernel

private theorem ok_root_4_2_10_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.l.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.l suffix2172 = some suffix2173 := by decide +kernel

private theorem ok_root_4_2_10_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.l.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.r suffix2173 = some suffix2174 := by decide +kernel

private theorem ok_root_4_2_10_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.l.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.l suffix2174 = some suffix2175 := by decide +kernel

private theorem ok_root_4_2_10_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.l.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.r suffix2175 = some suffix2176 := by decide +kernel

private theorem ok_root_4_2_10_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.l.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.l suffix2176 = some suffix2177 := by decide +kernel

private theorem ok_root_4_2_10_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.l.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.r suffix2177 = some suffix2178 := by decide +kernel

private theorem ok_root_4_2_10_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.l.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.l suffix2178 = some suffix2179 := by decide +kernel

private theorem ok_root_4_2_10_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.l.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.r suffix2179 = some suffix2184 := by decide +kernel

private theorem ok_root_4_2_10_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.l.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.l suffix2184 = some suffix2185 := by decide +kernel

private theorem ok_root_4_2_10_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.l.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.r suffix2185 = some suffix2186 := by decide +kernel

private theorem ok_root_4_2_10_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.l.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.l suffix2186 = some suffix2187 := by decide +kernel

private theorem ok_root_4_2_10_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.l.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.r suffix2187 = some suffix2188 := by decide +kernel

private theorem ok_root_4_2_10_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.l.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.l suffix2188 = some suffix2189 := by decide +kernel

private theorem ok_root_4_2_10_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.l.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.r suffix2189 = some suffix2190 := by decide +kernel

private theorem ok_root_4_2_10_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.l.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.l suffix2190 = some suffix2191 := by decide +kernel

private theorem ok_root_4_2_10_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.l.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.r suffix2191 = some suffix2222 := by decide +kernel

private theorem ok_root_4_2_10_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.l.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.l suffix2222 = some suffix2223 := by decide +kernel

private theorem ok_root_4_2_10_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.l.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.r suffix2223 = some suffix2256 := by decide +kernel

private theorem ok_root_4_2_10_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.l.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.l suffix2256 = some suffix2257 := by decide +kernel

private theorem ok_root_4_2_10_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.l.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.r suffix2257 = some suffix2258 := by decide +kernel

private theorem ok_root_4_2_10_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.l.r T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.l suffix2258 = some suffix2259 := by decide +kernel

private theorem ok_root_4_2_10_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.l.r T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.r suffix2259 = some suffix2284 := by decide +kernel

private theorem ok_root_4_2_10_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.l.r T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.l suffix2284 = some suffix2285 := by decide +kernel

private theorem ok_root_4_2_10_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.l.r T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.r suffix2285 = some suffix2314 := by decide +kernel

private theorem ok_root_4_2_10_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.l.r T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.l suffix2314 = some suffix2347 := by decide +kernel

private theorem ok_root_4_2_10_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.l.r T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.r suffix2347 = some suffix2380 := by decide +kernel

private theorem ok_root_4_2_10_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.l.r T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.l suffix2380 = some suffix2381 := by decide +kernel

private theorem ok_root_4_2_10_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.l.r T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.r suffix2381 = some suffix2405 := by decide +kernel

private theorem ok_root_4_2_10_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.l.r T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.l suffix2405 = some suffix2433 := by decide +kernel

private theorem ok_root_4_2_10_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.l.r T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.r suffix2433 = some suffix2466 := by decide +kernel

private theorem ok_root_4_2_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.l T4_2.r T5_10.l suffix2169 = some suffix2466 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_1.l T3_4.l T4_2.r T5_10.l suffix2170 = some suffix2466
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2178)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
            · exact ok_root_4_2_10_b2_b0
            · exact ok_root_4_2_10_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2173)
            · exact ok_root_4_2_10_b2_b2
            · exact ok_root_4_2_10_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
            · exact ok_root_4_2_10_b2_b4
            · exact ok_root_4_2_10_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2177)
            · exact ok_root_4_2_10_b2_b6
            · exact ok_root_4_2_10_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
            · exact ok_root_4_2_10_b2_b8
            · exact ok_root_4_2_10_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
            · exact ok_root_4_2_10_b2_b10
            · exact ok_root_4_2_10_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2187)
            · exact ok_root_4_2_10_b2_b12
            · exact ok_root_4_2_10_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2189)
            · exact ok_root_4_2_10_b2_b14
            · exact ok_root_4_2_10_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2284)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
            · exact ok_root_4_2_10_b2_b16
            · exact ok_root_4_2_10_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
            · exact ok_root_4_2_10_b2_b18
            · exact ok_root_4_2_10_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
            · exact ok_root_4_2_10_b2_b20
            · exact ok_root_4_2_10_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2259)
            · exact ok_root_4_2_10_b2_b22
            · exact ok_root_4_2_10_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2380)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
            · exact ok_root_4_2_10_b2_b24
            · exact ok_root_4_2_10_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
            · exact ok_root_4_2_10_b2_b26
            · exact ok_root_4_2_10_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2381)
            · exact ok_root_4_2_10_b2_b28
            · exact ok_root_4_2_10_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2433)
            · exact ok_root_4_2_10_b2_b30
            · exact ok_root_4_2_10_b2_b31

private theorem ok_root_4_2_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.l T4_2.r T5_10.r suffix2466 = some suffix2619 := by decide +kernel

private theorem ok_root_4_2_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.r T4_2.l T5_10.l suffix2619 = some suffix2620 := by decide +kernel

private theorem ok_root_4_2_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.r T4_2.l T5_10.r suffix2620 = some suffix2621 := by decide +kernel

private theorem ok_root_4_2_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.r T4_2.r T5_10.l suffix2621 = some suffix2630 := by decide +kernel

private theorem ok_root_4_2_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.r T4_2.r T5_10.r suffix2630 = some suffix2637 := by decide +kernel

private theorem ok_root_4_2_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.l T4_2.l T5_10.l suffix2637 = some suffix2638 := by decide +kernel

private theorem ok_root_4_2_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.l T4_2.l T5_10.r suffix2638 = some suffix2639 := by decide +kernel

private theorem ok_root_4_2_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.l T4_2.r T5_10.l suffix2639 = some suffix2820 := by decide +kernel

private theorem ok_root_4_2_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.l T4_2.r T5_10.r suffix2820 = some suffix2867 := by decide +kernel

private theorem ok_root_4_2_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.r T4_2.l T5_10.l suffix2867 = some suffix2868 := by decide +kernel

private theorem ok_root_4_2_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.r T4_2.l T5_10.r suffix2868 = some suffix2868 := by decide +kernel

private theorem ok_root_4_2_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.r T4_2.r T5_10.l suffix2868 = some suffix2875 := by decide +kernel

private theorem ok_root_4_2_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.r T4_2.r T5_10.r suffix2875 = some suffix2887 := by decide +kernel

private theorem ok_root_4_2_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_1.l T3_4.l T4_2.l T5_10.l suffix2887 = some suffix2894 := by decide +kernel

private theorem ok_root_4_2_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_1.l T3_4.l T4_2.l T5_10.r suffix2894 = some suffix2895 := by decide +kernel

private theorem ok_root_4_2_10_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.l suffix2896 = some suffix2897 := by decide +kernel

private theorem ok_root_4_2_10_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.r suffix2897 = some suffix2898 := by decide +kernel

private theorem ok_root_4_2_10_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.l suffix2898 = some suffix2899 := by decide +kernel

private theorem ok_root_4_2_10_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.r suffix2899 = some suffix2932 := by decide +kernel

private theorem ok_root_4_2_10_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.l suffix2932 = some suffix2933 := by decide +kernel

private theorem ok_root_4_2_10_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.r suffix2933 = some suffix2946 := by decide +kernel

private theorem ok_root_4_2_10_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.l suffix2946 = some suffix2947 := by decide +kernel

private theorem ok_root_4_2_10_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.r suffix2947 = some suffix2979 := by decide +kernel

private theorem ok_root_4_2_10_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.l suffix2979 = some suffix2980 := by decide +kernel

private theorem ok_root_4_2_10_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.r suffix2980 = some suffix2981 := by decide +kernel

private theorem ok_root_4_2_10_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.l suffix2981 = some suffix3014 := by decide +kernel

private theorem ok_root_4_2_10_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.r suffix3014 = some suffix3047 := by decide +kernel

private theorem ok_root_4_2_10_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.l suffix3047 = some suffix3050 := by decide +kernel

private theorem ok_root_4_2_10_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.r suffix3050 = some suffix3070 := by decide +kernel

private theorem ok_root_4_2_10_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.l suffix3070 = some suffix3093 := by decide +kernel

private theorem ok_root_4_2_10_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.r suffix3093 = some suffix3126 := by decide +kernel

private theorem ok_root_4_2_10_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.l suffix3126 = some suffix3127 := by decide +kernel

private theorem ok_root_4_2_10_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.r suffix3127 = some suffix3128 := by decide +kernel

private theorem ok_root_4_2_10_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.l suffix3128 = some suffix3129 := by decide +kernel

private theorem ok_root_4_2_10_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.r suffix3129 = some suffix3130 := by decide +kernel

private theorem ok_root_4_2_10_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.l suffix3130 = some suffix3130 := by decide +kernel

private theorem ok_root_4_2_10_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.r suffix3130 = some suffix3131 := by decide +kernel

private theorem ok_root_4_2_10_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.l suffix3131 = some suffix3132 := by decide +kernel

private theorem ok_root_4_2_10_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.r suffix3132 = some suffix3148 := by decide +kernel

private theorem ok_root_4_2_10_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.l suffix3148 = some suffix3149 := by decide +kernel

private theorem ok_root_4_2_10_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.r suffix3149 = some suffix3150 := by decide +kernel

private theorem ok_root_4_2_10_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.l suffix3150 = some suffix3151 := by decide +kernel

private theorem ok_root_4_2_10_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.r suffix3151 = some suffix3152 := by decide +kernel

private theorem ok_root_4_2_10_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.l suffix3152 = some suffix3152 := by decide +kernel

private theorem ok_root_4_2_10_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.r suffix3152 = some suffix3153 := by decide +kernel

private theorem ok_root_4_2_10_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.l suffix3153 = some suffix3154 := by decide +kernel

private theorem ok_root_4_2_10_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.r suffix3154 = some suffix3181 := by decide +kernel

private theorem ok_root_4_2_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_1.l T3_4.l T4_2.r T5_10.l suffix2895 = some suffix3181 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.l T3_4.l T4_2.r T5_10.l suffix2896 = some suffix3181
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2897)
            · exact ok_root_4_2_10_b18_b0
            · exact ok_root_4_2_10_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
            · exact ok_root_4_2_10_b18_b2
            · exact ok_root_4_2_10_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
            · exact ok_root_4_2_10_b18_b4
            · exact ok_root_4_2_10_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
            · exact ok_root_4_2_10_b18_b6
            · exact ok_root_4_2_10_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2980)
            · exact ok_root_4_2_10_b18_b8
            · exact ok_root_4_2_10_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3014)
            · exact ok_root_4_2_10_b18_b10
            · exact ok_root_4_2_10_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3050)
            · exact ok_root_4_2_10_b18_b12
            · exact ok_root_4_2_10_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3093)
            · exact ok_root_4_2_10_b18_b14
            · exact ok_root_4_2_10_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
            · exact ok_root_4_2_10_b18_b16
            · exact ok_root_4_2_10_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
            · exact ok_root_4_2_10_b18_b18
            · exact ok_root_4_2_10_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
            · exact ok_root_4_2_10_b18_b20
            · exact ok_root_4_2_10_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3132)
            · exact ok_root_4_2_10_b18_b22
            · exact ok_root_4_2_10_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
            · exact ok_root_4_2_10_b18_b24
            · exact ok_root_4_2_10_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
            · exact ok_root_4_2_10_b18_b26
            · exact ok_root_4_2_10_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3152)
            · exact ok_root_4_2_10_b18_b28
            · exact ok_root_4_2_10_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3154)
            · exact ok_root_4_2_10_b18_b30
            · exact ok_root_4_2_10_b18_b31

private theorem ok_root_4_2_10_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.r.l suffix3182 = some suffix3183 := by decide +kernel

private theorem ok_root_4_2_10_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.r.r suffix3183 = some suffix3184 := by decide +kernel

private theorem ok_root_4_2_10_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.r.l suffix3184 = some suffix3217 := by decide +kernel

private theorem ok_root_4_2_10_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.r.r suffix3217 = some suffix3227 := by decide +kernel

private theorem ok_root_4_2_10_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.r.l suffix3227 = some suffix3228 := by decide +kernel

private theorem ok_root_4_2_10_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.r.r suffix3228 = some suffix3229 := by decide +kernel

private theorem ok_root_4_2_10_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.r.l suffix3229 = some suffix3262 := by decide +kernel

private theorem ok_root_4_2_10_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.r.r suffix3262 = some suffix3281 := by decide +kernel

private theorem ok_root_4_2_10_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.r.l suffix3281 = some suffix3282 := by decide +kernel

private theorem ok_root_4_2_10_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.r.r suffix3282 = some suffix3283 := by decide +kernel

private theorem ok_root_4_2_10_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.r.l suffix3283 = some suffix3316 := by decide +kernel

private theorem ok_root_4_2_10_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.r.r suffix3316 = some suffix3331 := by decide +kernel

private theorem ok_root_4_2_10_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.r.l suffix3331 = some suffix3332 := by decide +kernel

private theorem ok_root_4_2_10_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.r.r suffix3332 = some suffix3333 := by decide +kernel

private theorem ok_root_4_2_10_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.r.l suffix3333 = some suffix3366 := by decide +kernel

private theorem ok_root_4_2_10_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.r.r suffix3366 = some suffix3395 := by decide +kernel

private theorem ok_root_4_2_10_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.r.l suffix3395 = some suffix3396 := by decide +kernel

private theorem ok_root_4_2_10_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.r.r suffix3396 = some suffix3396 := by decide +kernel

private theorem ok_root_4_2_10_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.r.l suffix3396 = some suffix3397 := by decide +kernel

private theorem ok_root_4_2_10_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.r.r suffix3397 = some suffix3398 := by decide +kernel

private theorem ok_root_4_2_10_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.r.l suffix3398 = some suffix3399 := by decide +kernel

private theorem ok_root_4_2_10_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.r.r suffix3399 = some suffix3400 := by decide +kernel

private theorem ok_root_4_2_10_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.r T5_10.r.l suffix3400 = some suffix3422 := by decide +kernel

private theorem ok_root_4_2_10_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.r T5_10.r.r suffix3422 = some suffix3423 := by decide +kernel

private theorem ok_root_4_2_10_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.l T5_10.r.l suffix3423 = some suffix3424 := by decide +kernel

private theorem ok_root_4_2_10_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.l T5_10.r.r suffix3424 = some suffix3425 := by decide +kernel

private theorem ok_root_4_2_10_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.r T5_10.r.l suffix3425 = some suffix3426 := by decide +kernel

private theorem ok_root_4_2_10_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.r T5_10.r.r suffix3426 = some suffix3427 := by decide +kernel

private theorem ok_root_4_2_10_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.l T5_10.r.l suffix3427 = some suffix3428 := by decide +kernel

private theorem ok_root_4_2_10_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.l T5_10.r.r suffix3428 = some suffix3429 := by decide +kernel

private theorem ok_root_4_2_10_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.r T5_10.r.l suffix3429 = some suffix3462 := by decide +kernel

private theorem ok_root_4_2_10_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.r T5_10.r.r suffix3462 = some suffix3491 := by decide +kernel

private theorem ok_root_4_2_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_1.l T3_4.l T4_2.r T5_10.r suffix3181 = some suffix3491 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.l T3_4.l T4_2.r T5_10.r suffix3182 = some suffix3491
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3395)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3281)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
            · exact ok_root_4_2_10_b19_b0
            · exact ok_root_4_2_10_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
            · exact ok_root_4_2_10_b19_b2
            · exact ok_root_4_2_10_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
            · exact ok_root_4_2_10_b19_b4
            · exact ok_root_4_2_10_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3262)
            · exact ok_root_4_2_10_b19_b6
            · exact ok_root_4_2_10_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3331)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3282)
            · exact ok_root_4_2_10_b19_b8
            · exact ok_root_4_2_10_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3316)
            · exact ok_root_4_2_10_b19_b10
            · exact ok_root_4_2_10_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3332)
            · exact ok_root_4_2_10_b19_b12
            · exact ok_root_4_2_10_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3366)
            · exact ok_root_4_2_10_b19_b14
            · exact ok_root_4_2_10_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3423)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3398)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3396)
            · exact ok_root_4_2_10_b19_b16
            · exact ok_root_4_2_10_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3397)
            · exact ok_root_4_2_10_b19_b18
            · exact ok_root_4_2_10_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3399)
            · exact ok_root_4_2_10_b19_b20
            · exact ok_root_4_2_10_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3422)
            · exact ok_root_4_2_10_b19_b22
            · exact ok_root_4_2_10_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3424)
            · exact ok_root_4_2_10_b19_b24
            · exact ok_root_4_2_10_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3426)
            · exact ok_root_4_2_10_b19_b26
            · exact ok_root_4_2_10_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3428)
            · exact ok_root_4_2_10_b19_b28
            · exact ok_root_4_2_10_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3462)
            · exact ok_root_4_2_10_b19_b30
            · exact ok_root_4_2_10_b19_b31

private theorem ok_root_4_2_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_1.l T3_4.r T4_2.l T5_10.l suffix3491 = some suffix3492 := by decide +kernel

private theorem ok_root_4_2_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_1.l T3_4.r T4_2.l T5_10.r suffix3492 = some suffix3493 := by decide +kernel

private theorem ok_root_4_2_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_1.l T3_4.r T4_2.r T5_10.l suffix3493 = some suffix3525 := by decide +kernel

private theorem ok_root_4_2_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_1.l T3_4.r T4_2.r T5_10.r suffix3525 = some suffix3610 := by decide +kernel

private theorem ok_root_4_2_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_1.r T3_4.l T4_2.l T5_10.l suffix3610 = some suffix3611 := by decide +kernel

private theorem ok_root_4_2_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_1.r T3_4.l T4_2.l T5_10.r suffix3611 = some suffix3612 := by decide +kernel

private theorem ok_root_4_2_10_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_2.r.l T5_10.l.l suffix3613 = some suffix3614 := by decide +kernel

private theorem ok_root_4_2_10_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_2.r.l T5_10.l.r suffix3614 = some suffix3615 := by decide +kernel

private theorem ok_root_4_2_10_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_2.r.r T5_10.l.l suffix3615 = some suffix3647 := by decide +kernel

private theorem ok_root_4_2_10_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_2.r.r T5_10.l.r suffix3647 = some suffix3680 := by decide +kernel

private theorem ok_root_4_2_10_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_2.r.l T5_10.l.l suffix3680 = some suffix3681 := by decide +kernel

private theorem ok_root_4_2_10_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_2.r.l T5_10.l.r suffix3681 = some suffix3697 := by decide +kernel

private theorem ok_root_4_2_10_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_2.r.r T5_10.l.l suffix3697 = some suffix3727 := by decide +kernel

private theorem ok_root_4_2_10_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_2.r.r T5_10.l.r suffix3727 = some suffix3760 := by decide +kernel

private theorem ok_root_4_2_10_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_2.r.l T5_10.l.l suffix3760 = some suffix3761 := by decide +kernel

private theorem ok_root_4_2_10_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_2.r.l T5_10.l.r suffix3761 = some suffix3762 := by decide +kernel

private theorem ok_root_4_2_10_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_2.r.r T5_10.l.l suffix3762 = some suffix3775 := by decide +kernel

private theorem ok_root_4_2_10_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_2.r.r T5_10.l.r suffix3775 = some suffix3799 := by decide +kernel

private theorem ok_root_4_2_10_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_2.r.l T5_10.l.l suffix3799 = some suffix3800 := by decide +kernel

private theorem ok_root_4_2_10_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_2.r.l T5_10.l.r suffix3800 = some suffix3801 := by decide +kernel

private theorem ok_root_4_2_10_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_2.r.r T5_10.l.l suffix3801 = some suffix3817 := by decide +kernel

private theorem ok_root_4_2_10_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_2.r.r T5_10.l.r suffix3817 = some suffix3842 := by decide +kernel

private theorem ok_root_4_2_10_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_2.r.l T5_10.l.l suffix3842 = some suffix3843 := by decide +kernel

private theorem ok_root_4_2_10_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_2.r.l T5_10.l.r suffix3843 = some suffix3844 := by decide +kernel

private theorem ok_root_4_2_10_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_2.r.r T5_10.l.l suffix3844 = some suffix3845 := by decide +kernel

private theorem ok_root_4_2_10_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_2.r.r T5_10.l.r suffix3845 = some suffix3846 := by decide +kernel

private theorem ok_root_4_2_10_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_2.r.l T5_10.l.l suffix3846 = some suffix3846 := by decide +kernel

private theorem ok_root_4_2_10_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_2.r.l T5_10.l.r suffix3846 = some suffix3847 := by decide +kernel

private theorem ok_root_4_2_10_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_2.r.r T5_10.l.l suffix3847 = some suffix3858 := by decide +kernel

private theorem ok_root_4_2_10_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_2.r.r T5_10.l.r suffix3858 = some suffix3889 := by decide +kernel

private theorem ok_root_4_2_10_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_2.r.l T5_10.l.l suffix3889 = some suffix3889 := by decide +kernel

private theorem ok_root_4_2_10_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_2.r.l T5_10.l.r suffix3889 = some suffix3889 := by decide +kernel

private theorem ok_root_4_2_10_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_2.r.r T5_10.l.l suffix3889 = some suffix3890 := by decide +kernel

private theorem ok_root_4_2_10_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_2.r.r T5_10.l.r suffix3890 = some suffix3891 := by decide +kernel

private theorem ok_root_4_2_10_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_2.r.l T5_10.l.l suffix3891 = some suffix3891 := by decide +kernel

private theorem ok_root_4_2_10_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_2.r.l T5_10.l.r suffix3891 = some suffix3891 := by decide +kernel

private theorem ok_root_4_2_10_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_2.r.r T5_10.l.l suffix3891 = some suffix3896 := by decide +kernel

private theorem ok_root_4_2_10_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_2.r.r T5_10.l.r suffix3896 = some suffix3916 := by decide +kernel

private theorem ok_root_4_2_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_1.r T3_4.l T4_2.r T5_10.l suffix3612 = some suffix3916 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.r T3_4.l T4_2.r T5_10.l suffix3613 = some suffix3916
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3842)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3760)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3680)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3614)
            · exact ok_root_4_2_10_b26_b0
            · exact ok_root_4_2_10_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3647)
            · exact ok_root_4_2_10_b26_b2
            · exact ok_root_4_2_10_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3681)
            · exact ok_root_4_2_10_b26_b4
            · exact ok_root_4_2_10_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3727)
            · exact ok_root_4_2_10_b26_b6
            · exact ok_root_4_2_10_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3799)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3761)
            · exact ok_root_4_2_10_b26_b8
            · exact ok_root_4_2_10_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
            · exact ok_root_4_2_10_b26_b10
            · exact ok_root_4_2_10_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
            · exact ok_root_4_2_10_b26_b12
            · exact ok_root_4_2_10_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3817)
            · exact ok_root_4_2_10_b26_b14
            · exact ok_root_4_2_10_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3889)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3846)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3843)
            · exact ok_root_4_2_10_b26_b16
            · exact ok_root_4_2_10_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3845)
            · exact ok_root_4_2_10_b26_b18
            · exact ok_root_4_2_10_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3847)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3846)
            · exact ok_root_4_2_10_b26_b20
            · exact ok_root_4_2_10_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3858)
            · exact ok_root_4_2_10_b26_b22
            · exact ok_root_4_2_10_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3889)
            · exact ok_root_4_2_10_b26_b24
            · exact ok_root_4_2_10_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3890)
            · exact ok_root_4_2_10_b26_b26
            · exact ok_root_4_2_10_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
            · exact ok_root_4_2_10_b26_b28
            · exact ok_root_4_2_10_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3896)
            · exact ok_root_4_2_10_b26_b30
            · exact ok_root_4_2_10_b26_b31

private theorem ok_root_4_2_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_1.r T3_4.l T4_2.r T5_10.r suffix3916 = some suffix4153 := by decide +kernel

private theorem ok_root_4_2_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_1.r T3_4.r T4_2.l T5_10.l suffix4153 = some suffix4153 := by decide +kernel

private theorem ok_root_4_2_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_1.r T3_4.r T4_2.l T5_10.r suffix4153 = some suffix4154 := by decide +kernel

private theorem ok_root_4_2_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_1.r T3_4.r T4_2.r T5_10.l suffix4154 = some suffix4215 := by decide +kernel

private theorem ok_root_4_2_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_1.r T3_4.r T4_2.r T5_10.r suffix4215 = some suffix4328 := by decide +kernel

private theorem ok_root_4_2_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_1.v).add T3_4.v).add T4_2.v).add T5_10.v) T1_4 T2_1 T3_4 T4_2 T5_10 suffix2147 = some suffix4328 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_1 T3_4 T4_2 T5_10 suffix2148 = some suffix4328
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2887)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2637)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
            · exact ok_root_4_2_10_b0
            · exact ok_root_4_2_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2466)
            · exact ok_root_4_2_10_b2
            · exact ok_root_4_2_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2620)
            · exact ok_root_4_2_10_b4
            · exact ok_root_4_2_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2630)
            · exact ok_root_4_2_10_b6
            · exact ok_root_4_2_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
            · exact ok_root_4_2_10_b8
            · exact ok_root_4_2_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
            · exact ok_root_4_2_10_b10
            · exact ok_root_4_2_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2868)
            · exact ok_root_4_2_10_b12
            · exact ok_root_4_2_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2875)
            · exact ok_root_4_2_10_b14
            · exact ok_root_4_2_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3610)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2894)
            · exact ok_root_4_2_10_b16
            · exact ok_root_4_2_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3181)
            · exact ok_root_4_2_10_b18
            · exact ok_root_4_2_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3492)
            · exact ok_root_4_2_10_b20
            · exact ok_root_4_2_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3525)
            · exact ok_root_4_2_10_b22
            · exact ok_root_4_2_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3611)
            · exact ok_root_4_2_10_b24
            · exact ok_root_4_2_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3916)
            · exact ok_root_4_2_10_b26
            · exact ok_root_4_2_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4153)
            · exact ok_root_4_2_10_b28
            · exact ok_root_4_2_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4215)
            · exact ok_root_4_2_10_b30
            · exact ok_root_4_2_10_b31

private theorem ok_root_4_2_11 : run_root_4_2 T5_11 suffix4328 = some suffix4355 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix2095 = some suffix4355 := by
  have h12 : allH [] run_root_4_2 suffix4355 = some suffix4355 := rfl
  have h11 := prepend (f := run_root_4_2) ok_root_4_2_11 h12
  have h10 := prepend (f := run_root_4_2) ok_root_4_2_10 h11
  have h9 := prepend (f := run_root_4_2) ok_root_4_2_9 h10
  have h8 := prepend (f := run_root_4_2) ok_root_4_2_8 h9
  have h7 := prepend (f := run_root_4_2) ok_root_4_2_7 h8
  have h6 := prepend (f := run_root_4_2) ok_root_4_2_6 h7
  have h5 := prepend (f := run_root_4_2) ok_root_4_2_5 h6
  have h4 := prepend (f := run_root_4_2) ok_root_4_2_4 h5
  have h3 := prepend (f := run_root_4_2) ok_root_4_2_3 h4
  have h2 := prepend (f := run_root_4_2) ok_root_4_2_2 h3
  have h1 := prepend (f := run_root_4_2) ok_root_4_2_1 h2
  have h0 := prepend (f := run_root_4_2) ok_root_4_2_0 h1
  exact h0

private noncomputable def run_root_4_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_1.v).add T3_4.v).add T4_3.v).add v.v) T1_4 T2_1 T3_4 T4_3 v

private theorem ok_root_4_3_0 : run_root_4_3 T5_0 suffix4355 = some suffix4356 := by decide +kernel

private theorem ok_root_4_3_1 : run_root_4_3 T5_1 suffix4356 = some suffix4356 := by decide +kernel

private theorem ok_root_4_3_2 : run_root_4_3 T5_2 suffix4356 = some suffix4356 := by decide +kernel

private theorem ok_root_4_3_3 : run_root_4_3 T5_3 suffix4356 = some suffix4356 := by decide +kernel

private theorem ok_root_4_3_4 : run_root_4_3 T5_4 suffix4356 = some suffix4356 := by decide +kernel

private theorem ok_root_4_3_5 : run_root_4_3 T5_5 suffix4356 = some suffix4356 := by decide +kernel

private theorem ok_root_4_3_6 : run_root_4_3 T5_6 suffix4356 = some suffix4356 := by decide +kernel

private theorem ok_root_4_3_7 : run_root_4_3 T5_7 suffix4356 = some suffix4356 := by decide +kernel

private theorem ok_root_4_3_8 : run_root_4_3 T5_8 suffix4356 = some suffix4357 := by decide +kernel

private theorem ok_root_4_3_9 : run_root_4_3 T5_9 suffix4357 = some suffix4403 := by decide +kernel

private theorem ok_root_4_3_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.l T4_3.l T5_10.l suffix4404 = some suffix4505 := by decide +kernel

private theorem ok_root_4_3_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.l T4_3.l T5_10.r suffix4505 = some suffix4607 := by decide +kernel

private theorem ok_root_4_3_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.l T4_3.r T5_10.l suffix4607 = some suffix4608 := by decide +kernel

private theorem ok_root_4_3_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.l T4_3.r T5_10.r suffix4608 = some suffix4609 := by decide +kernel

private theorem ok_root_4_3_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.r T4_3.l T5_10.l suffix4609 = some suffix4614 := by decide +kernel

private theorem ok_root_4_3_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.r T4_3.l T5_10.r suffix4614 = some suffix4624 := by decide +kernel

private theorem ok_root_4_3_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.r T4_3.r T5_10.l suffix4624 = some suffix4624 := by decide +kernel

private theorem ok_root_4_3_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.r T4_3.r T5_10.r suffix4624 = some suffix4625 := by decide +kernel

private theorem ok_root_4_3_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.l T4_3.l T5_10.l suffix4625 = some suffix4769 := by decide +kernel

private theorem ok_root_4_3_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.l T4_3.l T5_10.r suffix4769 = some suffix4840 := by decide +kernel

private theorem ok_root_4_3_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.l T4_3.r T5_10.l suffix4840 = some suffix4843 := by decide +kernel

private theorem ok_root_4_3_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.l T4_3.r T5_10.r suffix4843 = some suffix4844 := by decide +kernel

private theorem ok_root_4_3_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.r T4_3.l T5_10.l suffix4844 = some suffix4853 := by decide +kernel

private theorem ok_root_4_3_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.r T4_3.l T5_10.r suffix4853 = some suffix4863 := by decide +kernel

private theorem ok_root_4_3_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.r T4_3.r T5_10.l suffix4863 = some suffix4864 := by decide +kernel

private theorem ok_root_4_3_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.r T4_3.r T5_10.r suffix4864 = some suffix4865 := by decide +kernel

private theorem ok_root_4_3_10_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.l.l suffix4866 = some suffix4867 := by decide +kernel

private theorem ok_root_4_3_10_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.l.r suffix4867 = some suffix4900 := by decide +kernel

private theorem ok_root_4_3_10_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.l.l suffix4900 = some suffix4901 := by decide +kernel

private theorem ok_root_4_3_10_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.l.r suffix4901 = some suffix4902 := by decide +kernel

private theorem ok_root_4_3_10_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.l.l suffix4902 = some suffix4903 := by decide +kernel

private theorem ok_root_4_3_10_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.l.r suffix4903 = some suffix4933 := by decide +kernel

private theorem ok_root_4_3_10_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.l.l suffix4933 = some suffix4934 := by decide +kernel

private theorem ok_root_4_3_10_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.l.r suffix4934 = some suffix4945 := by decide +kernel

private theorem ok_root_4_3_10_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.l.l suffix4945 = some suffix4978 := by decide +kernel

private theorem ok_root_4_3_10_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.l.r suffix4978 = some suffix5011 := by decide +kernel

private theorem ok_root_4_3_10_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.l.l suffix5011 = some suffix5012 := by decide +kernel

private theorem ok_root_4_3_10_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.l.r suffix5012 = some suffix5045 := by decide +kernel

private theorem ok_root_4_3_10_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.l.l suffix5045 = some suffix5076 := by decide +kernel

private theorem ok_root_4_3_10_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.l.r suffix5076 = some suffix5109 := by decide +kernel

private theorem ok_root_4_3_10_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.l.l suffix5109 = some suffix5125 := by decide +kernel

private theorem ok_root_4_3_10_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.l.r suffix5125 = some suffix5155 := by decide +kernel

private theorem ok_root_4_3_10_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.l T5_10.l.l suffix5155 = some suffix5156 := by decide +kernel

private theorem ok_root_4_3_10_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.l T5_10.l.r suffix5156 = some suffix5185 := by decide +kernel

private theorem ok_root_4_3_10_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.r T5_10.l.l suffix5185 = some suffix5186 := by decide +kernel

private theorem ok_root_4_3_10_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.r T5_10.l.r suffix5186 = some suffix5203 := by decide +kernel

private theorem ok_root_4_3_10_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.l T5_10.l.l suffix5203 = some suffix5204 := by decide +kernel

private theorem ok_root_4_3_10_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.l T5_10.l.r suffix5204 = some suffix5230 := by decide +kernel

private theorem ok_root_4_3_10_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.r T5_10.l.l suffix5230 = some suffix5231 := by decide +kernel

private theorem ok_root_4_3_10_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.r T5_10.l.r suffix5231 = some suffix5249 := by decide +kernel

private theorem ok_root_4_3_10_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.l T5_10.l.l suffix5249 = some suffix5278 := by decide +kernel

private theorem ok_root_4_3_10_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.l T5_10.l.r suffix5278 = some suffix5311 := by decide +kernel

private theorem ok_root_4_3_10_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.r T5_10.l.l suffix5311 = some suffix5312 := by decide +kernel

private theorem ok_root_4_3_10_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.r T5_10.l.r suffix5312 = some suffix5345 := by decide +kernel

private theorem ok_root_4_3_10_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.l T5_10.l.l suffix5345 = some suffix5366 := by decide +kernel

private theorem ok_root_4_3_10_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.l T5_10.l.r suffix5366 = some suffix5399 := by decide +kernel

private theorem ok_root_4_3_10_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.r T5_10.l.l suffix5399 = some suffix5418 := by decide +kernel

private theorem ok_root_4_3_10_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.r T5_10.l.r suffix5418 = some suffix5451 := by decide +kernel

private theorem ok_root_4_3_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_1.l T3_4.l T4_3.l T5_10.l suffix4865 = some suffix5451 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.l T3_4.l T4_3.l T5_10.l suffix4866 = some suffix5451
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5155)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4945)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4867)
            · exact ok_root_4_3_10_b16_b0
            · exact ok_root_4_3_10_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4901)
            · exact ok_root_4_3_10_b16_b2
            · exact ok_root_4_3_10_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4903)
            · exact ok_root_4_3_10_b16_b4
            · exact ok_root_4_3_10_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4934)
            · exact ok_root_4_3_10_b16_b6
            · exact ok_root_4_3_10_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4978)
            · exact ok_root_4_3_10_b16_b8
            · exact ok_root_4_3_10_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5012)
            · exact ok_root_4_3_10_b16_b10
            · exact ok_root_4_3_10_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
            · exact ok_root_4_3_10_b16_b12
            · exact ok_root_4_3_10_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5125)
            · exact ok_root_4_3_10_b16_b14
            · exact ok_root_4_3_10_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5249)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5203)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5156)
            · exact ok_root_4_3_10_b16_b16
            · exact ok_root_4_3_10_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5186)
            · exact ok_root_4_3_10_b16_b18
            · exact ok_root_4_3_10_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5204)
            · exact ok_root_4_3_10_b16_b20
            · exact ok_root_4_3_10_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5231)
            · exact ok_root_4_3_10_b16_b22
            · exact ok_root_4_3_10_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5345)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5278)
            · exact ok_root_4_3_10_b16_b24
            · exact ok_root_4_3_10_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5312)
            · exact ok_root_4_3_10_b16_b26
            · exact ok_root_4_3_10_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5366)
            · exact ok_root_4_3_10_b16_b28
            · exact ok_root_4_3_10_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5418)
            · exact ok_root_4_3_10_b16_b30
            · exact ok_root_4_3_10_b16_b31

private theorem ok_root_4_3_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.l suffix5452 = some suffix5485 := by decide +kernel

private theorem ok_root_4_3_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.r suffix5485 = some suffix5502 := by decide +kernel

private theorem ok_root_4_3_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.l suffix5502 = some suffix5523 := by decide +kernel

private theorem ok_root_4_3_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.r suffix5523 = some suffix5524 := by decide +kernel

private theorem ok_root_4_3_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.l suffix5524 = some suffix5557 := by decide +kernel

private theorem ok_root_4_3_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.r suffix5557 = some suffix5586 := by decide +kernel

private theorem ok_root_4_3_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.l suffix5586 = some suffix5612 := by decide +kernel

private theorem ok_root_4_3_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.r suffix5612 = some suffix5635 := by decide +kernel

private theorem ok_root_4_3_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.r.l suffix5635 = some suffix5668 := by decide +kernel

private theorem ok_root_4_3_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.r.r suffix5668 = some suffix5696 := by decide +kernel

private theorem ok_root_4_3_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.r.l suffix5696 = some suffix5729 := by decide +kernel

private theorem ok_root_4_3_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.r.r suffix5729 = some suffix5753 := by decide +kernel

private theorem ok_root_4_3_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.r.l suffix5753 = some suffix5786 := by decide +kernel

private theorem ok_root_4_3_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.r.r suffix5786 = some suffix5819 := by decide +kernel

private theorem ok_root_4_3_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.r.l suffix5819 = some suffix5852 := by decide +kernel

private theorem ok_root_4_3_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.r.r suffix5852 = some suffix5885 := by decide +kernel

private theorem ok_root_4_3_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.l suffix5885 = some suffix5917 := by decide +kernel

private theorem ok_root_4_3_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.r suffix5917 = some suffix5934 := by decide +kernel

private theorem ok_root_4_3_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.l suffix5934 = some suffix5961 := by decide +kernel

private theorem ok_root_4_3_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.r suffix5961 = some suffix5978 := by decide +kernel

private theorem ok_root_4_3_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.l suffix5978 = some suffix6011 := by decide +kernel

private theorem ok_root_4_3_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.r suffix6011 = some suffix6041 := by decide +kernel

private theorem ok_root_4_3_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.l suffix6041 = some suffix6073 := by decide +kernel

private theorem ok_root_4_3_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.r suffix6073 = some suffix6106 := by decide +kernel

private theorem ok_root_4_3_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.l T5_10.r.l suffix6106 = some suffix6139 := by decide +kernel

private theorem ok_root_4_3_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.l T5_10.r.r suffix6139 = some suffix6171 := by decide +kernel

private theorem ok_root_4_3_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.r T5_10.r.l suffix6171 = some suffix6204 := by decide +kernel

private theorem ok_root_4_3_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.r T5_10.r.r suffix6204 = some suffix6237 := by decide +kernel

private theorem ok_root_4_3_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.l T5_10.r.l suffix6237 = some suffix6270 := by decide +kernel

private theorem ok_root_4_3_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.l T5_10.r.r suffix6270 = some suffix6303 := by decide +kernel

private theorem ok_root_4_3_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.r T5_10.r.l suffix6303 = some suffix6336 := by decide +kernel

private theorem ok_root_4_3_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.r T5_10.r.r suffix6336 = some suffix6369 := by decide +kernel

private theorem ok_root_4_3_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_1.l T3_4.l T4_3.l T5_10.r suffix5451 = some suffix6369 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.l T3_4.l T4_3.l T5_10.r suffix5452 = some suffix6369
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5885)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5635)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5524)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5485)
            · exact ok_root_4_3_10_b17_b0
            · exact ok_root_4_3_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5523)
            · exact ok_root_4_3_10_b17_b2
            · exact ok_root_4_3_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5557)
            · exact ok_root_4_3_10_b17_b4
            · exact ok_root_4_3_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5612)
            · exact ok_root_4_3_10_b17_b6
            · exact ok_root_4_3_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5668)
            · exact ok_root_4_3_10_b17_b8
            · exact ok_root_4_3_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5729)
            · exact ok_root_4_3_10_b17_b10
            · exact ok_root_4_3_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5786)
            · exact ok_root_4_3_10_b17_b12
            · exact ok_root_4_3_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5852)
            · exact ok_root_4_3_10_b17_b14
            · exact ok_root_4_3_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6106)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5978)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5917)
            · exact ok_root_4_3_10_b17_b16
            · exact ok_root_4_3_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5961)
            · exact ok_root_4_3_10_b17_b18
            · exact ok_root_4_3_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6011)
            · exact ok_root_4_3_10_b17_b20
            · exact ok_root_4_3_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6073)
            · exact ok_root_4_3_10_b17_b22
            · exact ok_root_4_3_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6237)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6139)
            · exact ok_root_4_3_10_b17_b24
            · exact ok_root_4_3_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6204)
            · exact ok_root_4_3_10_b17_b26
            · exact ok_root_4_3_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6270)
            · exact ok_root_4_3_10_b17_b28
            · exact ok_root_4_3_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6336)
            · exact ok_root_4_3_10_b17_b30
            · exact ok_root_4_3_10_b17_b31

private theorem ok_root_4_3_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_1.l T3_4.l T4_3.r T5_10.l suffix6369 = some suffix6401 := by decide +kernel

private theorem ok_root_4_3_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_1.l T3_4.l T4_3.r T5_10.r suffix6401 = some suffix6553 := by decide +kernel

private theorem ok_root_4_3_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_1.l T3_4.r T4_3.l T5_10.l suffix6553 = some suffix6671 := by decide +kernel

private theorem ok_root_4_3_10_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.r.l T4_3.l.l T5_10.r.l suffix6672 = some suffix6695 := by decide +kernel

private theorem ok_root_4_3_10_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.r.l T4_3.l.l T5_10.r.r suffix6695 = some suffix6715 := by decide +kernel

private theorem ok_root_4_3_10_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.r.l T4_3.l.r T5_10.r.l suffix6715 = some suffix6725 := by decide +kernel

private theorem ok_root_4_3_10_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.r.l T4_3.l.r T5_10.r.r suffix6725 = some suffix6737 := by decide +kernel

private theorem ok_root_4_3_10_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.r.r T4_3.l.l T5_10.r.l suffix6737 = some suffix6738 := by decide +kernel

private theorem ok_root_4_3_10_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.r.r T4_3.l.l T5_10.r.r suffix6738 = some suffix6739 := by decide +kernel

private theorem ok_root_4_3_10_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.r.r T4_3.l.r T5_10.r.l suffix6739 = some suffix6739 := by decide +kernel

private theorem ok_root_4_3_10_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.r.r T4_3.l.r T5_10.r.r suffix6739 = some suffix6740 := by decide +kernel

private theorem ok_root_4_3_10_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.r.l T4_3.l.l T5_10.r.l suffix6740 = some suffix6773 := by decide +kernel

private theorem ok_root_4_3_10_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.r.l T4_3.l.l T5_10.r.r suffix6773 = some suffix6805 := by decide +kernel

private theorem ok_root_4_3_10_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.r.l T4_3.l.r T5_10.r.l suffix6805 = some suffix6835 := by decide +kernel

private theorem ok_root_4_3_10_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.r.l T4_3.l.r T5_10.r.r suffix6835 = some suffix6866 := by decide +kernel

private theorem ok_root_4_3_10_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.r.r T4_3.l.l T5_10.r.l suffix6866 = some suffix6867 := by decide +kernel

private theorem ok_root_4_3_10_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.r.r T4_3.l.l T5_10.r.r suffix6867 = some suffix6868 := by decide +kernel

private theorem ok_root_4_3_10_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.r.r T4_3.l.r T5_10.r.l suffix6868 = some suffix6869 := by decide +kernel

private theorem ok_root_4_3_10_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.r.r T4_3.l.r T5_10.r.r suffix6869 = some suffix6870 := by decide +kernel

private theorem ok_root_4_3_10_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.r.l T4_3.l.l T5_10.r.l suffix6870 = some suffix6892 := by decide +kernel

private theorem ok_root_4_3_10_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.r.l T4_3.l.l T5_10.r.r suffix6892 = some suffix6916 := by decide +kernel

private theorem ok_root_4_3_10_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.r.l T4_3.l.r T5_10.r.l suffix6916 = some suffix6934 := by decide +kernel

private theorem ok_root_4_3_10_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.r.l T4_3.l.r T5_10.r.r suffix6934 = some suffix6959 := by decide +kernel

private theorem ok_root_4_3_10_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.r.r T4_3.l.l T5_10.r.l suffix6959 = some suffix6960 := by decide +kernel

private theorem ok_root_4_3_10_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.r.r T4_3.l.l T5_10.r.r suffix6960 = some suffix6961 := by decide +kernel

private theorem ok_root_4_3_10_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.r.r T4_3.l.r T5_10.r.l suffix6961 = some suffix6962 := by decide +kernel

private theorem ok_root_4_3_10_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.r.r T4_3.l.r T5_10.r.r suffix6962 = some suffix6963 := by decide +kernel

private theorem ok_root_4_3_10_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.r T3_4.r.l T4_3.l.l T5_10.r.l suffix6963 = some suffix6996 := by decide +kernel

private theorem ok_root_4_3_10_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.r T3_4.r.l T4_3.l.l T5_10.r.r suffix6996 = some suffix7029 := by decide +kernel

private theorem ok_root_4_3_10_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.r T3_4.r.l T4_3.l.r T5_10.r.l suffix7029 = some suffix7062 := by decide +kernel

private theorem ok_root_4_3_10_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.r T3_4.r.l T4_3.l.r T5_10.r.r suffix7062 = some suffix7095 := by decide +kernel

private theorem ok_root_4_3_10_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.r T3_4.r.r T4_3.l.l T5_10.r.l suffix7095 = some suffix7096 := by decide +kernel

private theorem ok_root_4_3_10_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.r T3_4.r.r T4_3.l.l T5_10.r.r suffix7096 = some suffix7097 := by decide +kernel

private theorem ok_root_4_3_10_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.r T3_4.r.r T4_3.l.r T5_10.r.l suffix7097 = some suffix7098 := by decide +kernel

private theorem ok_root_4_3_10_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.r T3_4.r.r T4_3.l.r T5_10.r.r suffix7098 = some suffix7099 := by decide +kernel

private theorem ok_root_4_3_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_1.l T3_4.r T4_3.l T5_10.r suffix6671 = some suffix7099 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.l T3_4.r T4_3.l T5_10.r suffix6672 = some suffix7099
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6870)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6740)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6695)
            · exact ok_root_4_3_10_b21_b0
            · exact ok_root_4_3_10_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6725)
            · exact ok_root_4_3_10_b21_b2
            · exact ok_root_4_3_10_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6738)
            · exact ok_root_4_3_10_b21_b4
            · exact ok_root_4_3_10_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6739)
            · exact ok_root_4_3_10_b21_b6
            · exact ok_root_4_3_10_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6773)
            · exact ok_root_4_3_10_b21_b8
            · exact ok_root_4_3_10_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6835)
            · exact ok_root_4_3_10_b21_b10
            · exact ok_root_4_3_10_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6867)
            · exact ok_root_4_3_10_b21_b12
            · exact ok_root_4_3_10_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6869)
            · exact ok_root_4_3_10_b21_b14
            · exact ok_root_4_3_10_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6892)
            · exact ok_root_4_3_10_b21_b16
            · exact ok_root_4_3_10_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6934)
            · exact ok_root_4_3_10_b21_b18
            · exact ok_root_4_3_10_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6960)
            · exact ok_root_4_3_10_b21_b20
            · exact ok_root_4_3_10_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6962)
            · exact ok_root_4_3_10_b21_b22
            · exact ok_root_4_3_10_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7095)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
            · exact ok_root_4_3_10_b21_b24
            · exact ok_root_4_3_10_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7062)
            · exact ok_root_4_3_10_b21_b26
            · exact ok_root_4_3_10_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7096)
            · exact ok_root_4_3_10_b21_b28
            · exact ok_root_4_3_10_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7098)
            · exact ok_root_4_3_10_b21_b30
            · exact ok_root_4_3_10_b21_b31

private theorem ok_root_4_3_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_1.l T3_4.r T4_3.r T5_10.l suffix7099 = some suffix7102 := by decide +kernel

private theorem ok_root_4_3_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_1.l T3_4.r T4_3.r T5_10.r suffix7102 = some suffix7183 := by decide +kernel

private theorem ok_root_4_3_10_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.l T5_10.l.l suffix7184 = some suffix7217 := by decide +kernel

private theorem ok_root_4_3_10_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.l T5_10.l.r suffix7217 = some suffix7250 := by decide +kernel

private theorem ok_root_4_3_10_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.r T5_10.l.l suffix7250 = some suffix7251 := by decide +kernel

private theorem ok_root_4_3_10_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.r T5_10.l.r suffix7251 = some suffix7284 := by decide +kernel

private theorem ok_root_4_3_10_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.l T5_10.l.l suffix7284 = some suffix7317 := by decide +kernel

private theorem ok_root_4_3_10_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.l T5_10.l.r suffix7317 = some suffix7350 := by decide +kernel

private theorem ok_root_4_3_10_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.l suffix7350 = some suffix7380 := by decide +kernel

private theorem ok_root_4_3_10_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.r suffix7380 = some suffix7413 := by decide +kernel

private theorem ok_root_4_3_10_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.l suffix7413 = some suffix7439 := by decide +kernel

private theorem ok_root_4_3_10_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.r suffix7439 = some suffix7472 := by decide +kernel

private theorem ok_root_4_3_10_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.l suffix7472 = some suffix7473 := by decide +kernel

private theorem ok_root_4_3_10_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.r suffix7473 = some suffix7506 := by decide +kernel

private theorem ok_root_4_3_10_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.l suffix7506 = some suffix7539 := by decide +kernel

private theorem ok_root_4_3_10_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.r suffix7539 = some suffix7572 := by decide +kernel

private theorem ok_root_4_3_10_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.l suffix7572 = some suffix7602 := by decide +kernel

private theorem ok_root_4_3_10_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.r suffix7602 = some suffix7635 := by decide +kernel

private theorem ok_root_4_3_10_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.l.l suffix7635 = some suffix7667 := by decide +kernel

private theorem ok_root_4_3_10_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.l.r suffix7667 = some suffix7700 := by decide +kernel

private theorem ok_root_4_3_10_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.l.l suffix7700 = some suffix7733 := by decide +kernel

private theorem ok_root_4_3_10_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.l.r suffix7733 = some suffix7766 := by decide +kernel

private theorem ok_root_4_3_10_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.l.l suffix7766 = some suffix7797 := by decide +kernel

private theorem ok_root_4_3_10_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.l.r suffix7797 = some suffix7830 := by decide +kernel

private theorem ok_root_4_3_10_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.l suffix7830 = some suffix7862 := by decide +kernel

private theorem ok_root_4_3_10_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.r suffix7862 = some suffix7895 := by decide +kernel

private theorem ok_root_4_3_10_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.l suffix7895 = some suffix7909 := by decide +kernel

private theorem ok_root_4_3_10_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.r suffix7909 = some suffix7941 := by decide +kernel

private theorem ok_root_4_3_10_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.l suffix7941 = some suffix7942 := by decide +kernel

private theorem ok_root_4_3_10_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.r suffix7942 = some suffix7975 := by decide +kernel

private theorem ok_root_4_3_10_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.l suffix7975 = some suffix8002 := by decide +kernel

private theorem ok_root_4_3_10_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.r suffix8002 = some suffix8035 := by decide +kernel

private theorem ok_root_4_3_10_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.l suffix8035 = some suffix8068 := by decide +kernel

private theorem ok_root_4_3_10_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.r suffix8068 = some suffix8101 := by decide +kernel

private theorem ok_root_4_3_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_1.r T3_4.l T4_3.l T5_10.l suffix7183 = some suffix8101 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.r T3_4.l T4_3.l T5_10.l suffix7184 = some suffix8101
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7635)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7413)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7284)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7217)
            · exact ok_root_4_3_10_b24_b0
            · exact ok_root_4_3_10_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7251)
            · exact ok_root_4_3_10_b24_b2
            · exact ok_root_4_3_10_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7317)
            · exact ok_root_4_3_10_b24_b4
            · exact ok_root_4_3_10_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7380)
            · exact ok_root_4_3_10_b24_b6
            · exact ok_root_4_3_10_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7439)
            · exact ok_root_4_3_10_b24_b8
            · exact ok_root_4_3_10_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7473)
            · exact ok_root_4_3_10_b24_b10
            · exact ok_root_4_3_10_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7539)
            · exact ok_root_4_3_10_b24_b12
            · exact ok_root_4_3_10_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7602)
            · exact ok_root_4_3_10_b24_b14
            · exact ok_root_4_3_10_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7895)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7667)
            · exact ok_root_4_3_10_b24_b16
            · exact ok_root_4_3_10_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7733)
            · exact ok_root_4_3_10_b24_b18
            · exact ok_root_4_3_10_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7797)
            · exact ok_root_4_3_10_b24_b20
            · exact ok_root_4_3_10_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7862)
            · exact ok_root_4_3_10_b24_b22
            · exact ok_root_4_3_10_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7909)
            · exact ok_root_4_3_10_b24_b24
            · exact ok_root_4_3_10_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7942)
            · exact ok_root_4_3_10_b24_b26
            · exact ok_root_4_3_10_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8002)
            · exact ok_root_4_3_10_b24_b28
            · exact ok_root_4_3_10_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8068)
            · exact ok_root_4_3_10_b24_b30
            · exact ok_root_4_3_10_b24_b31

private theorem ok_root_4_3_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.l suffix8102 = some suffix8135 := by decide +kernel

private theorem ok_root_4_3_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.r suffix8135 = some suffix8155 := by decide +kernel

private theorem ok_root_4_3_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.l suffix8155 = some suffix8188 := by decide +kernel

private theorem ok_root_4_3_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.r suffix8188 = some suffix8212 := by decide +kernel

private theorem ok_root_4_3_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.l suffix8212 = some suffix8245 := by decide +kernel

private theorem ok_root_4_3_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.r suffix8245 = some suffix8278 := by decide +kernel

private theorem ok_root_4_3_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.l suffix8278 = some suffix8311 := by decide +kernel

private theorem ok_root_4_3_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.r suffix8311 = some suffix8344 := by decide +kernel

private theorem ok_root_4_3_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.l suffix8344 = some suffix8373 := by decide +kernel

private theorem ok_root_4_3_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.r suffix8373 = some suffix8383 := by decide +kernel

private theorem ok_root_4_3_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.l suffix8383 = some suffix8412 := by decide +kernel

private theorem ok_root_4_3_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.r suffix8412 = some suffix8413 := by decide +kernel

private theorem ok_root_4_3_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.l suffix8413 = some suffix8446 := by decide +kernel

private theorem ok_root_4_3_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.r suffix8446 = some suffix8470 := by decide +kernel

private theorem ok_root_4_3_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.l suffix8470 = some suffix8503 := by decide +kernel

private theorem ok_root_4_3_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.r suffix8503 = some suffix8531 := by decide +kernel

private theorem ok_root_4_3_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.l suffix8531 = some suffix8564 := by decide +kernel

private theorem ok_root_4_3_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.r suffix8564 = some suffix8597 := by decide +kernel

private theorem ok_root_4_3_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.l suffix8597 = some suffix8630 := by decide +kernel

private theorem ok_root_4_3_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.r suffix8630 = some suffix8663 := by decide +kernel

private theorem ok_root_4_3_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.l suffix8663 = some suffix8696 := by decide +kernel

private theorem ok_root_4_3_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.r suffix8696 = some suffix8729 := by decide +kernel

private theorem ok_root_4_3_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.l suffix8729 = some suffix8762 := by decide +kernel

private theorem ok_root_4_3_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.r suffix8762 = some suffix8795 := by decide +kernel

private theorem ok_root_4_3_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.l suffix8795 = some suffix8828 := by decide +kernel

private theorem ok_root_4_3_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.r suffix8828 = some suffix8851 := by decide +kernel

private theorem ok_root_4_3_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.l suffix8851 = some suffix8884 := by decide +kernel

private theorem ok_root_4_3_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.r suffix8884 = some suffix8915 := by decide +kernel

private theorem ok_root_4_3_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.l suffix8915 = some suffix8948 := by decide +kernel

private theorem ok_root_4_3_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.r suffix8948 = some suffix8981 := by decide +kernel

private theorem ok_root_4_3_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.l suffix8981 = some suffix9014 := by decide +kernel

private theorem ok_root_4_3_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.r suffix9014 = some suffix9047 := by decide +kernel

private theorem ok_root_4_3_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_1.r T3_4.l T4_3.l T5_10.r suffix8101 = some suffix9047 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.r T3_4.l T4_3.l T5_10.r suffix8102 = some suffix9047
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8531)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8344)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8135)
            · exact ok_root_4_3_10_b25_b0
            · exact ok_root_4_3_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8188)
            · exact ok_root_4_3_10_b25_b2
            · exact ok_root_4_3_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8245)
            · exact ok_root_4_3_10_b25_b4
            · exact ok_root_4_3_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8311)
            · exact ok_root_4_3_10_b25_b6
            · exact ok_root_4_3_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8413)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8373)
            · exact ok_root_4_3_10_b25_b8
            · exact ok_root_4_3_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8412)
            · exact ok_root_4_3_10_b25_b10
            · exact ok_root_4_3_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8446)
            · exact ok_root_4_3_10_b25_b12
            · exact ok_root_4_3_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8503)
            · exact ok_root_4_3_10_b25_b14
            · exact ok_root_4_3_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8795)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8663)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8564)
            · exact ok_root_4_3_10_b25_b16
            · exact ok_root_4_3_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8630)
            · exact ok_root_4_3_10_b25_b18
            · exact ok_root_4_3_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8696)
            · exact ok_root_4_3_10_b25_b20
            · exact ok_root_4_3_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8762)
            · exact ok_root_4_3_10_b25_b22
            · exact ok_root_4_3_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8828)
            · exact ok_root_4_3_10_b25_b24
            · exact ok_root_4_3_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8884)
            · exact ok_root_4_3_10_b25_b26
            · exact ok_root_4_3_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8948)
            · exact ok_root_4_3_10_b25_b28
            · exact ok_root_4_3_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9014)
            · exact ok_root_4_3_10_b25_b30
            · exact ok_root_4_3_10_b25_b31

private theorem ok_root_4_3_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_1.r T3_4.l T4_3.r T5_10.l suffix9047 = some suffix9220 := by decide +kernel

private theorem ok_root_4_3_10_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.r.l T5_10.r.l suffix9221 = some suffix9222 := by decide +kernel

private theorem ok_root_4_3_10_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.r.l T5_10.r.r suffix9222 = some suffix9223 := by decide +kernel

private theorem ok_root_4_3_10_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.r.r T5_10.r.l suffix9223 = some suffix9223 := by decide +kernel

private theorem ok_root_4_3_10_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.r.r T5_10.r.r suffix9223 = some suffix9223 := by decide +kernel

private theorem ok_root_4_3_10_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.r.l T5_10.r.l suffix9223 = some suffix9224 := by decide +kernel

private theorem ok_root_4_3_10_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.r.l T5_10.r.r suffix9224 = some suffix9225 := by decide +kernel

private theorem ok_root_4_3_10_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.r.r T5_10.r.l suffix9225 = some suffix9226 := by decide +kernel

private theorem ok_root_4_3_10_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.r.r T5_10.r.r suffix9226 = some suffix9227 := by decide +kernel

private theorem ok_root_4_3_10_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.r.l T5_10.r.l suffix9227 = some suffix9228 := by decide +kernel

private theorem ok_root_4_3_10_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.r.l T5_10.r.r suffix9228 = some suffix9229 := by decide +kernel

private theorem ok_root_4_3_10_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.r.r T5_10.r.l suffix9229 = some suffix9229 := by decide +kernel

private theorem ok_root_4_3_10_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.r.r T5_10.r.r suffix9229 = some suffix9229 := by decide +kernel

private theorem ok_root_4_3_10_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.r.l T5_10.r.l suffix9229 = some suffix9230 := by decide +kernel

private theorem ok_root_4_3_10_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.r.l T5_10.r.r suffix9230 = some suffix9231 := by decide +kernel

private theorem ok_root_4_3_10_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.r.r T5_10.r.l suffix9231 = some suffix9232 := by decide +kernel

private theorem ok_root_4_3_10_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.r.r T5_10.r.r suffix9232 = some suffix9233 := by decide +kernel

private theorem ok_root_4_3_10_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.r.l T5_10.r.l suffix9233 = some suffix9266 := by decide +kernel

private theorem ok_root_4_3_10_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.r.l T5_10.r.r suffix9266 = some suffix9297 := by decide +kernel

private theorem ok_root_4_3_10_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.r.r T5_10.r.l suffix9297 = some suffix9298 := by decide +kernel

private theorem ok_root_4_3_10_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.r.r T5_10.r.r suffix9298 = some suffix9299 := by decide +kernel

private theorem ok_root_4_3_10_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.r.l T5_10.r.l suffix9299 = some suffix9332 := by decide +kernel

private theorem ok_root_4_3_10_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.r.l T5_10.r.r suffix9332 = some suffix9365 := by decide +kernel

private theorem ok_root_4_3_10_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.r.r T5_10.r.l suffix9365 = some suffix9366 := by decide +kernel

private theorem ok_root_4_3_10_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.r.r T5_10.r.r suffix9366 = some suffix9367 := by decide +kernel

private theorem ok_root_4_3_10_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.r.l T5_10.r.l suffix9367 = some suffix9400 := by decide +kernel

private theorem ok_root_4_3_10_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.r.l T5_10.r.r suffix9400 = some suffix9425 := by decide +kernel

private theorem ok_root_4_3_10_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.r.r T5_10.r.l suffix9425 = some suffix9426 := by decide +kernel

private theorem ok_root_4_3_10_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.r.r T5_10.r.r suffix9426 = some suffix9427 := by decide +kernel

private theorem ok_root_4_3_10_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.r.l T5_10.r.l suffix9427 = some suffix9460 := by decide +kernel

private theorem ok_root_4_3_10_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.r.l T5_10.r.r suffix9460 = some suffix9493 := by decide +kernel

private theorem ok_root_4_3_10_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.r.r T5_10.r.l suffix9493 = some suffix9494 := by decide +kernel

private theorem ok_root_4_3_10_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.r.r T5_10.r.r suffix9494 = some suffix9495 := by decide +kernel

private theorem ok_root_4_3_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_1.r T3_4.l T4_3.r T5_10.r suffix9220 = some suffix9495 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.r T3_4.l T4_3.r T5_10.r suffix9221 = some suffix9495
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9233)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9227)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9223)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9222)
            · exact ok_root_4_3_10_b27_b0
            · exact ok_root_4_3_10_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9223)
            · exact ok_root_4_3_10_b27_b2
            · exact ok_root_4_3_10_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9224)
            · exact ok_root_4_3_10_b27_b4
            · exact ok_root_4_3_10_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9226)
            · exact ok_root_4_3_10_b27_b6
            · exact ok_root_4_3_10_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9229)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9228)
            · exact ok_root_4_3_10_b27_b8
            · exact ok_root_4_3_10_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9229)
            · exact ok_root_4_3_10_b27_b10
            · exact ok_root_4_3_10_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9230)
            · exact ok_root_4_3_10_b27_b12
            · exact ok_root_4_3_10_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9232)
            · exact ok_root_4_3_10_b27_b14
            · exact ok_root_4_3_10_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9367)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
            · exact ok_root_4_3_10_b27_b16
            · exact ok_root_4_3_10_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9298)
            · exact ok_root_4_3_10_b27_b18
            · exact ok_root_4_3_10_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9332)
            · exact ok_root_4_3_10_b27_b20
            · exact ok_root_4_3_10_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9366)
            · exact ok_root_4_3_10_b27_b22
            · exact ok_root_4_3_10_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9400)
            · exact ok_root_4_3_10_b27_b24
            · exact ok_root_4_3_10_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9426)
            · exact ok_root_4_3_10_b27_b26
            · exact ok_root_4_3_10_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9460)
            · exact ok_root_4_3_10_b27_b28
            · exact ok_root_4_3_10_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9494)
            · exact ok_root_4_3_10_b27_b30
            · exact ok_root_4_3_10_b27_b31

private theorem ok_root_4_3_10_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.l T3_4.r.l T4_3.l.l T5_10.l.l suffix9496 = some suffix9497 := by decide +kernel

private theorem ok_root_4_3_10_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.r.l T4_3.l.l T5_10.l.r suffix9497 = some suffix9530 := by decide +kernel

private theorem ok_root_4_3_10_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.l T3_4.r.l T4_3.l.r T5_10.l.l suffix9530 = some suffix9531 := by decide +kernel

private theorem ok_root_4_3_10_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.r.l T4_3.l.r T5_10.l.r suffix9531 = some suffix9562 := by decide +kernel

private theorem ok_root_4_3_10_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.l T3_4.r.r T4_3.l.l T5_10.l.l suffix9562 = some suffix9562 := by decide +kernel

private theorem ok_root_4_3_10_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.r.r T4_3.l.l T5_10.l.r suffix9562 = some suffix9563 := by decide +kernel

private theorem ok_root_4_3_10_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.l T3_4.r.r T4_3.l.r T5_10.l.l suffix9563 = some suffix9563 := by decide +kernel

private theorem ok_root_4_3_10_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.r.r T4_3.l.r T5_10.l.r suffix9563 = some suffix9564 := by decide +kernel

private theorem ok_root_4_3_10_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.r.l T4_3.l.l T5_10.l.l suffix9564 = some suffix9565 := by decide +kernel

private theorem ok_root_4_3_10_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.r.l T4_3.l.l T5_10.l.r suffix9565 = some suffix9597 := by decide +kernel

private theorem ok_root_4_3_10_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.r.l T4_3.l.r T5_10.l.l suffix9597 = some suffix9608 := by decide +kernel

private theorem ok_root_4_3_10_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.r.l T4_3.l.r T5_10.l.r suffix9608 = some suffix9639 := by decide +kernel

private theorem ok_root_4_3_10_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.r.r T4_3.l.l T5_10.l.l suffix9639 = some suffix9639 := by decide +kernel

private theorem ok_root_4_3_10_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.r.r T4_3.l.l T5_10.l.r suffix9639 = some suffix9640 := by decide +kernel

private theorem ok_root_4_3_10_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.r.r T4_3.l.r T5_10.l.l suffix9640 = some suffix9640 := by decide +kernel

private theorem ok_root_4_3_10_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.r.r T4_3.l.r T5_10.l.r suffix9640 = some suffix9641 := by decide +kernel

private theorem ok_root_4_3_10_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.r.l T4_3.l.l T5_10.l.l suffix9641 = some suffix9650 := by decide +kernel

private theorem ok_root_4_3_10_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.r.l T4_3.l.l T5_10.l.r suffix9650 = some suffix9681 := by decide +kernel

private theorem ok_root_4_3_10_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.r.l T4_3.l.r T5_10.l.l suffix9681 = some suffix9682 := by decide +kernel

private theorem ok_root_4_3_10_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.r.l T4_3.l.r T5_10.l.r suffix9682 = some suffix9715 := by decide +kernel

private theorem ok_root_4_3_10_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.r.r T4_3.l.l T5_10.l.l suffix9715 = some suffix9715 := by decide +kernel

private theorem ok_root_4_3_10_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.r.r T4_3.l.l T5_10.l.r suffix9715 = some suffix9716 := by decide +kernel

private theorem ok_root_4_3_10_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.r.r T4_3.l.r T5_10.l.l suffix9716 = some suffix9716 := by decide +kernel

private theorem ok_root_4_3_10_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.r.r T4_3.l.r T5_10.l.r suffix9716 = some suffix9717 := by decide +kernel

private theorem ok_root_4_3_10_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.r.l T4_3.l.l T5_10.l.l suffix9717 = some suffix9727 := by decide +kernel

private theorem ok_root_4_3_10_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.r.l T4_3.l.l T5_10.l.r suffix9727 = some suffix9759 := by decide +kernel

private theorem ok_root_4_3_10_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.r.l T4_3.l.r T5_10.l.l suffix9759 = some suffix9760 := by decide +kernel

private theorem ok_root_4_3_10_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.r.l T4_3.l.r T5_10.l.r suffix9760 = some suffix9793 := by decide +kernel

private theorem ok_root_4_3_10_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.r.r T4_3.l.l T5_10.l.l suffix9793 = some suffix9793 := by decide +kernel

private theorem ok_root_4_3_10_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.r.r T4_3.l.l T5_10.l.r suffix9793 = some suffix9794 := by decide +kernel

private theorem ok_root_4_3_10_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.r.r T4_3.l.r T5_10.l.l suffix9794 = some suffix9795 := by decide +kernel

private theorem ok_root_4_3_10_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.r.r T4_3.l.r T5_10.l.r suffix9795 = some suffix9796 := by decide +kernel

private theorem ok_root_4_3_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_1.r T3_4.r T4_3.l T5_10.l suffix9495 = some suffix9796 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.r T3_4.r T4_3.l T5_10.l suffix9496 = some suffix9796
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9641)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9564)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9562)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9497)
            · exact ok_root_4_3_10_b28_b0
            · exact ok_root_4_3_10_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
            · exact ok_root_4_3_10_b28_b2
            · exact ok_root_4_3_10_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9563)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9562)
            · exact ok_root_4_3_10_b28_b4
            · exact ok_root_4_3_10_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9563)
            · exact ok_root_4_3_10_b28_b6
            · exact ok_root_4_3_10_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9565)
            · exact ok_root_4_3_10_b28_b8
            · exact ok_root_4_3_10_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9608)
            · exact ok_root_4_3_10_b28_b10
            · exact ok_root_4_3_10_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9639)
            · exact ok_root_4_3_10_b28_b12
            · exact ok_root_4_3_10_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9640)
            · exact ok_root_4_3_10_b28_b14
            · exact ok_root_4_3_10_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9717)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9650)
            · exact ok_root_4_3_10_b28_b16
            · exact ok_root_4_3_10_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9682)
            · exact ok_root_4_3_10_b28_b18
            · exact ok_root_4_3_10_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9715)
            · exact ok_root_4_3_10_b28_b20
            · exact ok_root_4_3_10_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9716)
            · exact ok_root_4_3_10_b28_b22
            · exact ok_root_4_3_10_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9793)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9727)
            · exact ok_root_4_3_10_b28_b24
            · exact ok_root_4_3_10_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9760)
            · exact ok_root_4_3_10_b28_b26
            · exact ok_root_4_3_10_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9793)
            · exact ok_root_4_3_10_b28_b28
            · exact ok_root_4_3_10_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9795)
            · exact ok_root_4_3_10_b28_b30
            · exact ok_root_4_3_10_b28_b31

private theorem ok_root_4_3_10_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.r.l T4_3.l.l T5_10.r.l suffix9797 = some suffix9830 := by decide +kernel

private theorem ok_root_4_3_10_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.r.l T4_3.l.l T5_10.r.r suffix9830 = some suffix9862 := by decide +kernel

private theorem ok_root_4_3_10_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.r.l T4_3.l.r T5_10.r.l suffix9862 = some suffix9895 := by decide +kernel

private theorem ok_root_4_3_10_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.r.l T4_3.l.r T5_10.r.r suffix9895 = some suffix9928 := by decide +kernel

private theorem ok_root_4_3_10_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.r.r T4_3.l.l T5_10.r.l suffix9928 = some suffix9929 := by decide +kernel

private theorem ok_root_4_3_10_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.r.r T4_3.l.l T5_10.r.r suffix9929 = some suffix9930 := by decide +kernel

private theorem ok_root_4_3_10_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.r.r T4_3.l.r T5_10.r.l suffix9930 = some suffix9931 := by decide +kernel

private theorem ok_root_4_3_10_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.r.r T4_3.l.r T5_10.r.r suffix9931 = some suffix9932 := by decide +kernel

private theorem ok_root_4_3_10_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.r.l T4_3.l.l T5_10.r.l suffix9932 = some suffix9961 := by decide +kernel

private theorem ok_root_4_3_10_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.r.l T4_3.l.l T5_10.r.r suffix9961 = some suffix9977 := by decide +kernel

private theorem ok_root_4_3_10_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.r.l T4_3.l.r T5_10.r.l suffix9977 = some suffix10010 := by decide +kernel

private theorem ok_root_4_3_10_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.r.l T4_3.l.r T5_10.r.r suffix10010 = some suffix10038 := by decide +kernel

private theorem ok_root_4_3_10_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.r.r T4_3.l.l T5_10.r.l suffix10038 = some suffix10039 := by decide +kernel

private theorem ok_root_4_3_10_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.r.r T4_3.l.l T5_10.r.r suffix10039 = some suffix10040 := by decide +kernel

private theorem ok_root_4_3_10_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.r.r T4_3.l.r T5_10.r.l suffix10040 = some suffix10041 := by decide +kernel

private theorem ok_root_4_3_10_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.r.r T4_3.l.r T5_10.r.r suffix10041 = some suffix10042 := by decide +kernel

private theorem ok_root_4_3_10_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.r.l T4_3.l.l T5_10.r.l suffix10042 = some suffix10075 := by decide +kernel

private theorem ok_root_4_3_10_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.r.l T4_3.l.l T5_10.r.r suffix10075 = some suffix10108 := by decide +kernel

private theorem ok_root_4_3_10_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.r.l T4_3.l.r T5_10.r.l suffix10108 = some suffix10141 := by decide +kernel

private theorem ok_root_4_3_10_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.r.l T4_3.l.r T5_10.r.r suffix10141 = some suffix10174 := by decide +kernel

private theorem ok_root_4_3_10_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.r.r T4_3.l.l T5_10.r.l suffix10174 = some suffix10175 := by decide +kernel

private theorem ok_root_4_3_10_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.r.r T4_3.l.l T5_10.r.r suffix10175 = some suffix10176 := by decide +kernel

private theorem ok_root_4_3_10_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.r.r T4_3.l.r T5_10.r.l suffix10176 = some suffix10177 := by decide +kernel

private theorem ok_root_4_3_10_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.r.r T4_3.l.r T5_10.r.r suffix10177 = some suffix10178 := by decide +kernel

private theorem ok_root_4_3_10_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.r.l T4_3.l.l T5_10.r.l suffix10178 = some suffix10211 := by decide +kernel

private theorem ok_root_4_3_10_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.r.l T4_3.l.l T5_10.r.r suffix10211 = some suffix10241 := by decide +kernel

private theorem ok_root_4_3_10_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.r.l T4_3.l.r T5_10.r.l suffix10241 = some suffix10274 := by decide +kernel

private theorem ok_root_4_3_10_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.r.l T4_3.l.r T5_10.r.r suffix10274 = some suffix10307 := by decide +kernel

private theorem ok_root_4_3_10_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.r.r T4_3.l.l T5_10.r.l suffix10307 = some suffix10308 := by decide +kernel

private theorem ok_root_4_3_10_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.r.r T4_3.l.l T5_10.r.r suffix10308 = some suffix10309 := by decide +kernel

private theorem ok_root_4_3_10_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.r.r T4_3.l.r T5_10.r.l suffix10309 = some suffix10310 := by decide +kernel

private theorem ok_root_4_3_10_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.r.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.r.r T4_3.l.r T5_10.r.r suffix10310 = some suffix10311 := by decide +kernel

private theorem ok_root_4_3_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_1.r T3_4.r T4_3.l T5_10.r suffix9796 = some suffix10311 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.r T3_4.r T4_3.l T5_10.r suffix9797 = some suffix10311
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10042)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9932)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9928)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9830)
            · exact ok_root_4_3_10_b29_b0
            · exact ok_root_4_3_10_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9895)
            · exact ok_root_4_3_10_b29_b2
            · exact ok_root_4_3_10_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9929)
            · exact ok_root_4_3_10_b29_b4
            · exact ok_root_4_3_10_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9931)
            · exact ok_root_4_3_10_b29_b6
            · exact ok_root_4_3_10_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9961)
            · exact ok_root_4_3_10_b29_b8
            · exact ok_root_4_3_10_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10010)
            · exact ok_root_4_3_10_b29_b10
            · exact ok_root_4_3_10_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10039)
            · exact ok_root_4_3_10_b29_b12
            · exact ok_root_4_3_10_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10041)
            · exact ok_root_4_3_10_b29_b14
            · exact ok_root_4_3_10_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10178)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10075)
            · exact ok_root_4_3_10_b29_b16
            · exact ok_root_4_3_10_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
            · exact ok_root_4_3_10_b29_b18
            · exact ok_root_4_3_10_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10175)
            · exact ok_root_4_3_10_b29_b20
            · exact ok_root_4_3_10_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10177)
            · exact ok_root_4_3_10_b29_b22
            · exact ok_root_4_3_10_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10307)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10211)
            · exact ok_root_4_3_10_b29_b24
            · exact ok_root_4_3_10_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10274)
            · exact ok_root_4_3_10_b29_b26
            · exact ok_root_4_3_10_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10308)
            · exact ok_root_4_3_10_b29_b28
            · exact ok_root_4_3_10_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10310)
            · exact ok_root_4_3_10_b29_b30
            · exact ok_root_4_3_10_b29_b31

private theorem ok_root_4_3_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_1.r T3_4.r T4_3.r T5_10.l suffix10311 = some suffix10383 := by decide +kernel

private theorem ok_root_4_3_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_1.r T3_4.r T4_3.r T5_10.r suffix10383 = some suffix10540 := by decide +kernel

private theorem ok_root_4_3_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_1.v).add T3_4.v).add T4_3.v).add T5_10.v) T1_4 T2_1 T3_4 T4_3 T5_10 suffix4403 = some suffix10540 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_1 T3_4 T4_3 T5_10 suffix4404 = some suffix10540
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4625)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4609)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4505)
            · exact ok_root_4_3_10_b0
            · exact ok_root_4_3_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4608)
            · exact ok_root_4_3_10_b2
            · exact ok_root_4_3_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4624)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4614)
            · exact ok_root_4_3_10_b4
            · exact ok_root_4_3_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4624)
            · exact ok_root_4_3_10_b6
            · exact ok_root_4_3_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4844)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4769)
            · exact ok_root_4_3_10_b8
            · exact ok_root_4_3_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4843)
            · exact ok_root_4_3_10_b10
            · exact ok_root_4_3_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4853)
            · exact ok_root_4_3_10_b12
            · exact ok_root_4_3_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4864)
            · exact ok_root_4_3_10_b14
            · exact ok_root_4_3_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7183)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6553)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5451)
            · exact ok_root_4_3_10_b16
            · exact ok_root_4_3_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6401)
            · exact ok_root_4_3_10_b18
            · exact ok_root_4_3_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6671)
            · exact ok_root_4_3_10_b20
            · exact ok_root_4_3_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7102)
            · exact ok_root_4_3_10_b22
            · exact ok_root_4_3_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9495)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
            · exact ok_root_4_3_10_b24
            · exact ok_root_4_3_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9220)
            · exact ok_root_4_3_10_b26
            · exact ok_root_4_3_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9796)
            · exact ok_root_4_3_10_b28
            · exact ok_root_4_3_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10383)
            · exact ok_root_4_3_10_b30
            · exact ok_root_4_3_10_b31

private theorem ok_root_4_3_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_4.l T2_1.l T3_4.l T4_3.l T5_11.l suffix10541 = some suffix10543 := by decide +kernel

private theorem ok_root_4_3_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_4.l T2_1.l T3_4.l T4_3.l T5_11.r suffix10543 = some suffix10543 := by decide +kernel

private theorem ok_root_4_3_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_4.l T2_1.l T3_4.l T4_3.r T5_11.l suffix10543 = some suffix10544 := by decide +kernel

private theorem ok_root_4_3_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_4.l T2_1.l T3_4.l T4_3.r T5_11.r suffix10544 = some suffix10544 := by decide +kernel

private theorem ok_root_4_3_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_4.l T2_1.l T3_4.r T4_3.l T5_11.l suffix10544 = some suffix10545 := by decide +kernel

private theorem ok_root_4_3_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_4.l T2_1.l T3_4.r T4_3.l T5_11.r suffix10545 = some suffix10545 := by decide +kernel

private theorem ok_root_4_3_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_4.l T2_1.l T3_4.r T4_3.r T5_11.l suffix10545 = some suffix10546 := by decide +kernel

private theorem ok_root_4_3_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_4.l T2_1.l T3_4.r T4_3.r T5_11.r suffix10546 = some suffix10546 := by decide +kernel

private theorem ok_root_4_3_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_4.l T2_1.r T3_4.l T4_3.l T5_11.l suffix10546 = some suffix10547 := by decide +kernel

private theorem ok_root_4_3_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_4.l T2_1.r T3_4.l T4_3.l T5_11.r suffix10547 = some suffix10547 := by decide +kernel

private theorem ok_root_4_3_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_4.l T2_1.r T3_4.l T4_3.r T5_11.l suffix10547 = some suffix10547 := by decide +kernel

private theorem ok_root_4_3_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_4.l T2_1.r T3_4.l T4_3.r T5_11.r suffix10547 = some suffix10547 := by decide +kernel

private theorem ok_root_4_3_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_4.l T2_1.r T3_4.r T4_3.l T5_11.l suffix10547 = some suffix10548 := by decide +kernel

private theorem ok_root_4_3_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_4.l T2_1.r T3_4.r T4_3.l T5_11.r suffix10548 = some suffix10548 := by decide +kernel

private theorem ok_root_4_3_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_4.l T2_1.r T3_4.r T4_3.r T5_11.l suffix10548 = some suffix10548 := by decide +kernel

private theorem ok_root_4_3_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_4.l T2_1.r T3_4.r T4_3.r T5_11.r suffix10548 = some suffix10548 := by decide +kernel

private theorem ok_root_4_3_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_4.r T2_1.l T3_4.l T4_3.l T5_11.l suffix10548 = some suffix10666 := by decide +kernel

private theorem ok_root_4_3_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_4.r T2_1.l T3_4.l T4_3.l T5_11.r suffix10666 = some suffix10667 := by decide +kernel

private theorem ok_root_4_3_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_4.r T2_1.l T3_4.l T4_3.r T5_11.l suffix10667 = some suffix10704 := by decide +kernel

private theorem ok_root_4_3_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_4.r T2_1.l T3_4.l T4_3.r T5_11.r suffix10704 = some suffix10705 := by decide +kernel

private theorem ok_root_4_3_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_4.r T2_1.l T3_4.r T4_3.l T5_11.l suffix10705 = some suffix10818 := by decide +kernel

private theorem ok_root_4_3_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_4.r T2_1.l T3_4.r T4_3.l T5_11.r suffix10818 = some suffix10819 := by decide +kernel

private theorem ok_root_4_3_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_4.r T2_1.l T3_4.r T4_3.r T5_11.l suffix10819 = some suffix10866 := by decide +kernel

private theorem ok_root_4_3_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_4.r T2_1.l T3_4.r T4_3.r T5_11.r suffix10866 = some suffix10867 := by decide +kernel

private theorem ok_root_4_3_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_4.r T2_1.r T3_4.l T4_3.l T5_11.l suffix10867 = some suffix11008 := by decide +kernel

private theorem ok_root_4_3_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_4.r T2_1.r T3_4.l T4_3.l T5_11.r suffix11008 = some suffix11009 := by decide +kernel

private theorem ok_root_4_3_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_4.r T2_1.r T3_4.l T4_3.r T5_11.l suffix11009 = some suffix11080 := by decide +kernel

private theorem ok_root_4_3_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_4.r T2_1.r T3_4.l T4_3.r T5_11.r suffix11080 = some suffix11081 := by decide +kernel

private theorem ok_root_4_3_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_4.r T2_1.r T3_4.r T4_3.l T5_11.l suffix11081 = some suffix11218 := by decide +kernel

private theorem ok_root_4_3_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_4.r T2_1.r T3_4.r T4_3.l T5_11.r suffix11218 = some suffix11219 := by decide +kernel

private theorem ok_root_4_3_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_4.r T2_1.r T3_4.r T4_3.r T5_11.l suffix11219 = some suffix11304 := by decide +kernel

private theorem ok_root_4_3_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_4.r T2_1.r T3_4.r T4_3.r T5_11.r suffix11304 = some suffix11305 := by decide +kernel

private theorem ok_root_4_3_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_1.v).add T3_4.v).add T4_3.v).add T5_11.v) T1_4 T2_1 T3_4 T4_3 T5_11 suffix10540 = some suffix11305 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_1 T3_4 T4_3 T5_11 suffix10541 = some suffix11305
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10546)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10543)
            · exact ok_root_4_3_11_b0
            · exact ok_root_4_3_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10544)
            · exact ok_root_4_3_11_b2
            · exact ok_root_4_3_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10545)
            · exact ok_root_4_3_11_b4
            · exact ok_root_4_3_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10546)
            · exact ok_root_4_3_11_b6
            · exact ok_root_4_3_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10547)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10547)
            · exact ok_root_4_3_11_b8
            · exact ok_root_4_3_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10547)
            · exact ok_root_4_3_11_b10
            · exact ok_root_4_3_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
            · exact ok_root_4_3_11_b12
            · exact ok_root_4_3_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
            · exact ok_root_4_3_11_b14
            · exact ok_root_4_3_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10867)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10705)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10666)
            · exact ok_root_4_3_11_b16
            · exact ok_root_4_3_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10704)
            · exact ok_root_4_3_11_b18
            · exact ok_root_4_3_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10818)
            · exact ok_root_4_3_11_b20
            · exact ok_root_4_3_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10866)
            · exact ok_root_4_3_11_b22
            · exact ok_root_4_3_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11081)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11008)
            · exact ok_root_4_3_11_b24
            · exact ok_root_4_3_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
            · exact ok_root_4_3_11_b26
            · exact ok_root_4_3_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11218)
            · exact ok_root_4_3_11_b28
            · exact ok_root_4_3_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11304)
            · exact ok_root_4_3_11_b30
            · exact ok_root_4_3_11_b31

private theorem ok_root_4_3 : run_root_4 T4_3 suffix4355 = some suffix11305 := by
  have h12 : allH [] run_root_4_3 suffix11305 = some suffix11305 := rfl
  have h11 := prepend (f := run_root_4_3) ok_root_4_3_11 h12
  have h10 := prepend (f := run_root_4_3) ok_root_4_3_10 h11
  have h9 := prepend (f := run_root_4_3) ok_root_4_3_9 h10
  have h8 := prepend (f := run_root_4_3) ok_root_4_3_8 h9
  have h7 := prepend (f := run_root_4_3) ok_root_4_3_7 h8
  have h6 := prepend (f := run_root_4_3) ok_root_4_3_6 h7
  have h5 := prepend (f := run_root_4_3) ok_root_4_3_5 h6
  have h4 := prepend (f := run_root_4_3) ok_root_4_3_4 h5
  have h3 := prepend (f := run_root_4_3) ok_root_4_3_3 h4
  have h2 := prepend (f := run_root_4_3) ok_root_4_3_2 h3
  have h1 := prepend (f := run_root_4_3) ok_root_4_3_1 h2
  have h0 := prepend (f := run_root_4_3) ok_root_4_3_0 h1
  exact h0

private theorem ok_root_4_4 : run_root_4 T4_4 suffix11305 = some suffix11317 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix11317 = some suffix11320 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix11320 = some suffix11323 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix11323 = some suffix11323 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix11323 = some suffix11323 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix11323 = some suffix11323 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix11323 = some suffix11324 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix11324 = some suffix11326 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix2089 = some suffix11326 := by
  have h12 : allH [] run_root_4 suffix11326 = some suffix11326 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

private theorem ok_root_5 : run_root T3_5 suffix11326 = some suffix11357 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix11357 = some suffix11359 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix11359 = some suffix11366 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix11366 = some suffix11373 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix11373 = some suffix11399 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix11399 = some suffix11431 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix11431 = some suffix11447 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_1.v) T1_4 T2_1 L3 L4 L5 suffix0 = some suffix11447 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_1 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_01

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_4_1 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_1 L3 L4 L5 hs_4_1 = true := by
  rw [Replay04_01.original]
  exact Replay04_01.checked
#print axioms sub2_4_1
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_4_1 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
