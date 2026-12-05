import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell10_04
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_4.v).add v.v) T1_10 T2_4 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix49 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_4.v).add T3_1.v).add v.v) T1_10 T2_4 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix49 = some suffix50 := by decide +kernel

private noncomputable def run_root_1_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_4.v).add T3_1.v).add T4_1.v).add v.v) T1_10 T2_4 T3_1 T4_1 v

private theorem ok_root_1_1_0 : run_root_1_1 T5_0 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_1_1_1 : run_root_1_1 T5_1 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_1_1_2 : run_root_1_1 T5_2 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_1_1_3 : run_root_1_1 T5_3 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_1_1_4 : run_root_1_1 T5_4 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_1_1_5 : run_root_1_1 T5_5 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_1_1_6 : run_root_1_1 T5_6 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_1_1_7 : run_root_1_1 T5_7 suffix50 = some suffix54 := by decide +kernel

private theorem ok_root_1_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.l T4_1.l T5_8.l suffix55 = some suffix56 := by decide +kernel

private theorem ok_root_1_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.l T4_1.l T5_8.r suffix56 = some suffix56 := by decide +kernel

private theorem ok_root_1_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.l T4_1.r T5_8.l suffix56 = some suffix64 := by decide +kernel

private theorem ok_root_1_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.l T4_1.r T5_8.r suffix64 = some suffix72 := by decide +kernel

private theorem ok_root_1_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.r T4_1.l T5_8.l suffix72 = some suffix72 := by decide +kernel

private theorem ok_root_1_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.r T4_1.l T5_8.r suffix72 = some suffix72 := by decide +kernel

private theorem ok_root_1_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.r T4_1.r T5_8.l suffix72 = some suffix73 := by decide +kernel

private theorem ok_root_1_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.r T4_1.r T5_8.r suffix73 = some suffix74 := by decide +kernel

private theorem ok_root_1_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.l T4_1.l T5_8.l suffix74 = some suffix74 := by decide +kernel

private theorem ok_root_1_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.l T4_1.l T5_8.r suffix74 = some suffix74 := by decide +kernel

private theorem ok_root_1_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.l T4_1.r T5_8.l suffix74 = some suffix74 := by decide +kernel

private theorem ok_root_1_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.l T4_1.r T5_8.r suffix74 = some suffix75 := by decide +kernel

private theorem ok_root_1_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.r T4_1.l T5_8.l suffix75 = some suffix75 := by decide +kernel

private theorem ok_root_1_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.r T4_1.l T5_8.r suffix75 = some suffix75 := by decide +kernel

private theorem ok_root_1_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.r T4_1.r T5_8.l suffix75 = some suffix75 := by decide +kernel

private theorem ok_root_1_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.r T4_1.r T5_8.r suffix75 = some suffix75 := by decide +kernel

private theorem ok_root_1_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.l T4_1.l T5_8.l suffix75 = some suffix78 := by decide +kernel

private theorem ok_root_1_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.l T4_1.l T5_8.r suffix78 = some suffix82 := by decide +kernel

private theorem ok_root_1_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.l T4_1.r T5_8.l suffix82 = some suffix207 := by decide +kernel

private theorem ok_root_1_1_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.l suffix208 = some suffix209 := by decide +kernel

private theorem ok_root_1_1_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.r suffix209 = some suffix210 := by decide +kernel

private theorem ok_root_1_1_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.l suffix210 = some suffix211 := by decide +kernel

private theorem ok_root_1_1_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.r suffix211 = some suffix212 := by decide +kernel

private theorem ok_root_1_1_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.l suffix212 = some suffix213 := by decide +kernel

private theorem ok_root_1_1_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.r suffix213 = some suffix214 := by decide +kernel

private theorem ok_root_1_1_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.l suffix214 = some suffix245 := by decide +kernel

private theorem ok_root_1_1_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.r suffix245 = some suffix259 := by decide +kernel

private theorem ok_root_1_1_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.l suffix259 = some suffix260 := by decide +kernel

private theorem ok_root_1_1_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.r suffix260 = some suffix261 := by decide +kernel

private theorem ok_root_1_1_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.l suffix261 = some suffix262 := by decide +kernel

private theorem ok_root_1_1_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.r suffix262 = some suffix263 := by decide +kernel

private theorem ok_root_1_1_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.l suffix263 = some suffix264 := by decide +kernel

private theorem ok_root_1_1_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.r suffix264 = some suffix265 := by decide +kernel

private theorem ok_root_1_1_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.l suffix265 = some suffix287 := by decide +kernel

private theorem ok_root_1_1_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.r suffix287 = some suffix302 := by decide +kernel

private theorem ok_root_1_1_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.l suffix302 = some suffix303 := by decide +kernel

private theorem ok_root_1_1_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.r suffix303 = some suffix304 := by decide +kernel

private theorem ok_root_1_1_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.l suffix304 = some suffix305 := by decide +kernel

private theorem ok_root_1_1_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.r suffix305 = some suffix306 := by decide +kernel

private theorem ok_root_1_1_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.l suffix306 = some suffix335 := by decide +kernel

private theorem ok_root_1_1_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.r suffix335 = some suffix336 := by decide +kernel

private theorem ok_root_1_1_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.l suffix336 = some suffix369 := by decide +kernel

private theorem ok_root_1_1_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.r suffix369 = some suffix401 := by decide +kernel

private theorem ok_root_1_1_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.l suffix401 = some suffix402 := by decide +kernel

private theorem ok_root_1_1_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.r suffix402 = some suffix403 := by decide +kernel

private theorem ok_root_1_1_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.l suffix403 = some suffix404 := by decide +kernel

private theorem ok_root_1_1_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.r suffix404 = some suffix405 := by decide +kernel

private theorem ok_root_1_1_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.l suffix405 = some suffix422 := by decide +kernel

private theorem ok_root_1_1_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.r suffix422 = some suffix435 := by decide +kernel

private theorem ok_root_1_1_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.l suffix435 = some suffix468 := by decide +kernel

private theorem ok_root_1_1_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.r suffix468 = some suffix501 := by decide +kernel

private theorem ok_root_1_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.l T4_1.r T5_8.r suffix207 = some suffix501 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_4.l T3_1.l T4_1.r T5_8.r suffix208 = some suffix501
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix302)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix259)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix209)
            · exact ok_root_1_1_8_b19_b0
            · exact ok_root_1_1_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix211)
            · exact ok_root_1_1_8_b19_b2
            · exact ok_root_1_1_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix213)
            · exact ok_root_1_1_8_b19_b4
            · exact ok_root_1_1_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix245)
            · exact ok_root_1_1_8_b19_b6
            · exact ok_root_1_1_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix260)
            · exact ok_root_1_1_8_b19_b8
            · exact ok_root_1_1_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix262)
            · exact ok_root_1_1_8_b19_b10
            · exact ok_root_1_1_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix264)
            · exact ok_root_1_1_8_b19_b12
            · exact ok_root_1_1_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix287)
            · exact ok_root_1_1_8_b19_b14
            · exact ok_root_1_1_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix303)
            · exact ok_root_1_1_8_b19_b16
            · exact ok_root_1_1_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
            · exact ok_root_1_1_8_b19_b18
            · exact ok_root_1_1_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix335)
            · exact ok_root_1_1_8_b19_b20
            · exact ok_root_1_1_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
            · exact ok_root_1_1_8_b19_b22
            · exact ok_root_1_1_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
            · exact ok_root_1_1_8_b19_b24
            · exact ok_root_1_1_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
            · exact ok_root_1_1_8_b19_b26
            · exact ok_root_1_1_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
            · exact ok_root_1_1_8_b19_b28
            · exact ok_root_1_1_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
            · exact ok_root_1_1_8_b19_b30
            · exact ok_root_1_1_8_b19_b31

private theorem ok_root_1_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.r T4_1.l T5_8.l suffix501 = some suffix502 := by decide +kernel

private theorem ok_root_1_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.r T4_1.l T5_8.r suffix502 = some suffix503 := by decide +kernel

private theorem ok_root_1_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.r T4_1.r T5_8.l suffix503 = some suffix556 := by decide +kernel

private theorem ok_root_1_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.r T4_1.r T5_8.r suffix556 = some suffix723 := by decide +kernel

private theorem ok_root_1_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.l T4_1.l T5_8.l suffix723 = some suffix723 := by decide +kernel

private theorem ok_root_1_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.l T4_1.l T5_8.r suffix723 = some suffix724 := by decide +kernel

private theorem ok_root_1_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.l T4_1.r T5_8.l suffix724 = some suffix727 := by decide +kernel

private theorem ok_root_1_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.l T4_1.r T5_8.r suffix727 = some suffix787 := by decide +kernel

private theorem ok_root_1_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.r T4_1.l T5_8.l suffix787 = some suffix787 := by decide +kernel

private theorem ok_root_1_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.r T4_1.l T5_8.r suffix787 = some suffix787 := by decide +kernel

private theorem ok_root_1_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.r T4_1.r T5_8.l suffix787 = some suffix789 := by decide +kernel

private theorem ok_root_1_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.r T4_1.r T5_8.r suffix789 = some suffix826 := by decide +kernel

private theorem ok_root_1_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_4.v).add T3_1.v).add T4_1.v).add T5_8.v) T1_10 T2_4 T3_1 T4_1 T5_8 suffix54 = some suffix826 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_4 T3_1 T4_1 T5_8 suffix55 = some suffix826
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix72)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
            · exact ok_root_1_1_8_b0
            · exact ok_root_1_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
            · exact ok_root_1_1_8_b2
            · exact ok_root_1_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix72)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix72)
            · exact ok_root_1_1_8_b4
            · exact ok_root_1_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix73)
            · exact ok_root_1_1_8_b6
            · exact ok_root_1_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
            · exact ok_root_1_1_8_b8
            · exact ok_root_1_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
            · exact ok_root_1_1_8_b10
            · exact ok_root_1_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
            · exact ok_root_1_1_8_b12
            · exact ok_root_1_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
            · exact ok_root_1_1_8_b14
            · exact ok_root_1_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix723)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix82)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix78)
            · exact ok_root_1_1_8_b16
            · exact ok_root_1_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix207)
            · exact ok_root_1_1_8_b18
            · exact ok_root_1_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix502)
            · exact ok_root_1_1_8_b20
            · exact ok_root_1_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix556)
            · exact ok_root_1_1_8_b22
            · exact ok_root_1_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix723)
            · exact ok_root_1_1_8_b24
            · exact ok_root_1_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
            · exact ok_root_1_1_8_b26
            · exact ok_root_1_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
            · exact ok_root_1_1_8_b28
            · exact ok_root_1_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
            · exact ok_root_1_1_8_b30
            · exact ok_root_1_1_8_b31

private theorem ok_root_1_1_9 : run_root_1_1 T5_9 suffix826 = some suffix900 := by decide +kernel

private theorem ok_root_1_1_10 : run_root_1_1 T5_10 suffix900 = some suffix900 := by decide +kernel

private theorem ok_root_1_1_11 : run_root_1_1 T5_11 suffix900 = some suffix900 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix50 = some suffix900 := by
  have h12 : allH [] run_root_1_1 suffix900 = some suffix900 := rfl
  have h11 := prepend (f := run_root_1_1) ok_root_1_1_11 h12
  have h10 := prepend (f := run_root_1_1) ok_root_1_1_10 h11
  have h9 := prepend (f := run_root_1_1) ok_root_1_1_9 h10
  have h8 := prepend (f := run_root_1_1) ok_root_1_1_8 h9
  have h7 := prepend (f := run_root_1_1) ok_root_1_1_7 h8
  have h6 := prepend (f := run_root_1_1) ok_root_1_1_6 h7
  have h5 := prepend (f := run_root_1_1) ok_root_1_1_5 h6
  have h4 := prepend (f := run_root_1_1) ok_root_1_1_4 h5
  have h3 := prepend (f := run_root_1_1) ok_root_1_1_3 h4
  have h2 := prepend (f := run_root_1_1) ok_root_1_1_2 h3
  have h1 := prepend (f := run_root_1_1) ok_root_1_1_1 h2
  have h0 := prepend (f := run_root_1_1) ok_root_1_1_0 h1
  exact h0

private noncomputable def run_root_1_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_4.v).add T3_1.v).add T4_2.v).add v.v) T1_10 T2_4 T3_1 T4_2 v

private theorem ok_root_1_2_0 : run_root_1_2 T5_0 suffix900 = some suffix900 := by decide +kernel

private theorem ok_root_1_2_1 : run_root_1_2 T5_1 suffix900 = some suffix900 := by decide +kernel

private theorem ok_root_1_2_2 : run_root_1_2 T5_2 suffix900 = some suffix900 := by decide +kernel

private theorem ok_root_1_2_3 : run_root_1_2 T5_3 suffix900 = some suffix900 := by decide +kernel

private theorem ok_root_1_2_4 : run_root_1_2 T5_4 suffix900 = some suffix900 := by decide +kernel

private theorem ok_root_1_2_5 : run_root_1_2 T5_5 suffix900 = some suffix901 := by decide +kernel

private theorem ok_root_1_2_6 : run_root_1_2 T5_6 suffix901 = some suffix902 := by decide +kernel

private theorem ok_root_1_2_7 : run_root_1_2 T5_7 suffix902 = some suffix908 := by decide +kernel

private theorem ok_root_1_2_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.l T4_2.l T5_8.l suffix909 = some suffix910 := by decide +kernel

private theorem ok_root_1_2_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.l T4_2.l T5_8.r suffix910 = some suffix927 := by decide +kernel

private theorem ok_root_1_2_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.l T4_2.r T5_8.l suffix927 = some suffix928 := by decide +kernel

private theorem ok_root_1_2_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.l T4_2.r T5_8.r suffix928 = some suffix929 := by decide +kernel

private theorem ok_root_1_2_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.r T4_2.l T5_8.l suffix929 = some suffix930 := by decide +kernel

private theorem ok_root_1_2_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.r T4_2.l T5_8.r suffix930 = some suffix931 := by decide +kernel

private theorem ok_root_1_2_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_8.l.v) T1_10.l T2_4.l T3_1.r T4_2.r T5_8.l suffix931 = some suffix932 := by decide +kernel

private theorem ok_root_1_2_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_8.r.v) T1_10.l T2_4.l T3_1.r T4_2.r T5_8.r suffix932 = some suffix933 := by decide +kernel

private theorem ok_root_1_2_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.l T4_2.l T5_8.l suffix933 = some suffix934 := by decide +kernel

private theorem ok_root_1_2_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.l T4_2.l T5_8.r suffix934 = some suffix935 := by decide +kernel

private theorem ok_root_1_2_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.l T4_2.r T5_8.l suffix935 = some suffix935 := by decide +kernel

private theorem ok_root_1_2_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.l T4_2.r T5_8.r suffix935 = some suffix936 := by decide +kernel

private theorem ok_root_1_2_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.r T4_2.l T5_8.l suffix936 = some suffix936 := by decide +kernel

private theorem ok_root_1_2_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.r T4_2.l T5_8.r suffix936 = some suffix937 := by decide +kernel

private theorem ok_root_1_2_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_8.l.v) T1_10.l T2_4.r T3_1.r T4_2.r T5_8.l suffix937 = some suffix937 := by decide +kernel

private theorem ok_root_1_2_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_8.r.v) T1_10.l T2_4.r T3_1.r T4_2.r T5_8.r suffix937 = some suffix938 := by decide +kernel

private theorem ok_root_1_2_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.l T4_2.l T5_8.l suffix938 = some suffix1059 := by decide +kernel

private theorem ok_root_1_2_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.l suffix1060 = some suffix1061 := by decide +kernel

private theorem ok_root_1_2_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.r suffix1061 = some suffix1062 := by decide +kernel

private theorem ok_root_1_2_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.l suffix1062 = some suffix1063 := by decide +kernel

private theorem ok_root_1_2_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.r suffix1063 = some suffix1064 := by decide +kernel

private theorem ok_root_1_2_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.l suffix1064 = some suffix1065 := by decide +kernel

private theorem ok_root_1_2_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.r suffix1065 = some suffix1066 := by decide +kernel

private theorem ok_root_1_2_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.l suffix1066 = some suffix1099 := by decide +kernel

private theorem ok_root_1_2_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.r suffix1099 = some suffix1100 := by decide +kernel

private theorem ok_root_1_2_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.l suffix1100 = some suffix1101 := by decide +kernel

private theorem ok_root_1_2_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.r suffix1101 = some suffix1102 := by decide +kernel

private theorem ok_root_1_2_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.l suffix1102 = some suffix1103 := by decide +kernel

private theorem ok_root_1_2_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.r suffix1103 = some suffix1104 := by decide +kernel

private theorem ok_root_1_2_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.l suffix1104 = some suffix1137 := by decide +kernel

private theorem ok_root_1_2_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.r suffix1137 = some suffix1169 := by decide +kernel

private theorem ok_root_1_2_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.l suffix1169 = some suffix1170 := by decide +kernel

private theorem ok_root_1_2_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.r suffix1170 = some suffix1203 := by decide +kernel

private theorem ok_root_1_2_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.l suffix1203 = some suffix1204 := by decide +kernel

private theorem ok_root_1_2_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.r suffix1204 = some suffix1205 := by decide +kernel

private theorem ok_root_1_2_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.l suffix1205 = some suffix1206 := by decide +kernel

private theorem ok_root_1_2_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.r suffix1206 = some suffix1207 := by decide +kernel

private theorem ok_root_1_2_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.l suffix1207 = some suffix1240 := by decide +kernel

private theorem ok_root_1_2_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.r suffix1240 = some suffix1273 := by decide +kernel

private theorem ok_root_1_2_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.l suffix1273 = some suffix1306 := by decide +kernel

private theorem ok_root_1_2_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.r suffix1306 = some suffix1339 := by decide +kernel

private theorem ok_root_1_2_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.l suffix1339 = some suffix1340 := by decide +kernel

private theorem ok_root_1_2_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.r suffix1340 = some suffix1341 := by decide +kernel

private theorem ok_root_1_2_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.l suffix1341 = some suffix1342 := by decide +kernel

private theorem ok_root_1_2_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.r suffix1342 = some suffix1343 := by decide +kernel

private theorem ok_root_1_2_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.l suffix1343 = some suffix1376 := by decide +kernel

private theorem ok_root_1_2_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.r suffix1376 = some suffix1409 := by decide +kernel

private theorem ok_root_1_2_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.l suffix1409 = some suffix1442 := by decide +kernel

private theorem ok_root_1_2_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.r suffix1442 = some suffix1475 := by decide +kernel

private theorem ok_root_1_2_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.l T4_2.l T5_8.r suffix1059 = some suffix1475 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_4.l T3_1.l T4_2.l T5_8.r suffix1060 = some suffix1475
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1203)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
            · exact ok_root_1_2_8_b17_b0
            · exact ok_root_1_2_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
            · exact ok_root_1_2_8_b17_b2
            · exact ok_root_1_2_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_1_2_8_b17_b4
            · exact ok_root_1_2_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1099)
            · exact ok_root_1_2_8_b17_b6
            · exact ok_root_1_2_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
            · exact ok_root_1_2_8_b17_b8
            · exact ok_root_1_2_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
            · exact ok_root_1_2_8_b17_b10
            · exact ok_root_1_2_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
            · exact ok_root_1_2_8_b17_b12
            · exact ok_root_1_2_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
            · exact ok_root_1_2_8_b17_b14
            · exact ok_root_1_2_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1339)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1204)
            · exact ok_root_1_2_8_b17_b16
            · exact ok_root_1_2_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1206)
            · exact ok_root_1_2_8_b17_b18
            · exact ok_root_1_2_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1240)
            · exact ok_root_1_2_8_b17_b20
            · exact ok_root_1_2_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1306)
            · exact ok_root_1_2_8_b17_b22
            · exact ok_root_1_2_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1340)
            · exact ok_root_1_2_8_b17_b24
            · exact ok_root_1_2_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_1_2_8_b17_b26
            · exact ok_root_1_2_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
            · exact ok_root_1_2_8_b17_b28
            · exact ok_root_1_2_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1442)
            · exact ok_root_1_2_8_b17_b30
            · exact ok_root_1_2_8_b17_b31

private theorem ok_root_1_2_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.l T4_2.r T5_8.l suffix1475 = some suffix1484 := by decide +kernel

private theorem ok_root_1_2_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.l T4_2.r T5_8.r suffix1484 = some suffix1565 := by decide +kernel

private theorem ok_root_1_2_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.r T4_2.l T5_8.l suffix1565 = some suffix1700 := by decide +kernel

private theorem ok_root_1_2_8_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.l suffix1701 = some suffix1702 := by decide +kernel

private theorem ok_root_1_2_8_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.r suffix1702 = some suffix1703 := by decide +kernel

private theorem ok_root_1_2_8_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.l suffix1703 = some suffix1704 := by decide +kernel

private theorem ok_root_1_2_8_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.r suffix1704 = some suffix1705 := by decide +kernel

private theorem ok_root_1_2_8_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.l suffix1705 = some suffix1706 := by decide +kernel

private theorem ok_root_1_2_8_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.r suffix1706 = some suffix1706 := by decide +kernel

private theorem ok_root_1_2_8_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.l suffix1706 = some suffix1707 := by decide +kernel

private theorem ok_root_1_2_8_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.r suffix1707 = some suffix1708 := by decide +kernel

private theorem ok_root_1_2_8_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.l suffix1708 = some suffix1731 := by decide +kernel

private theorem ok_root_1_2_8_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.r suffix1731 = some suffix1749 := by decide +kernel

private theorem ok_root_1_2_8_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.l suffix1749 = some suffix1750 := by decide +kernel

private theorem ok_root_1_2_8_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.r suffix1750 = some suffix1751 := by decide +kernel

private theorem ok_root_1_2_8_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.l suffix1751 = some suffix1752 := by decide +kernel

private theorem ok_root_1_2_8_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.r suffix1752 = some suffix1753 := by decide +kernel

private theorem ok_root_1_2_8_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.l suffix1753 = some suffix1754 := by decide +kernel

private theorem ok_root_1_2_8_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.r suffix1754 = some suffix1755 := by decide +kernel

private theorem ok_root_1_2_8_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.l suffix1755 = some suffix1788 := by decide +kernel

private theorem ok_root_1_2_8_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.r suffix1788 = some suffix1813 := by decide +kernel

private theorem ok_root_1_2_8_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.l suffix1813 = some suffix1846 := by decide +kernel

private theorem ok_root_1_2_8_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.r suffix1846 = some suffix1877 := by decide +kernel

private theorem ok_root_1_2_8_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.l suffix1877 = some suffix1896 := by decide +kernel

private theorem ok_root_1_2_8_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.r suffix1896 = some suffix1897 := by decide +kernel

private theorem ok_root_1_2_8_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.l suffix1897 = some suffix1908 := by decide +kernel

private theorem ok_root_1_2_8_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.r suffix1908 = some suffix1909 := by decide +kernel

private theorem ok_root_1_2_8_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.l suffix1909 = some suffix1942 := by decide +kernel

private theorem ok_root_1_2_8_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.r suffix1942 = some suffix1975 := by decide +kernel

private theorem ok_root_1_2_8_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.l suffix1975 = some suffix2008 := by decide +kernel

private theorem ok_root_1_2_8_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.r suffix2008 = some suffix2041 := by decide +kernel

private theorem ok_root_1_2_8_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.l suffix2041 = some suffix2065 := by decide +kernel

private theorem ok_root_1_2_8_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.r suffix2065 = some suffix2087 := by decide +kernel

private theorem ok_root_1_2_8_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.l suffix2087 = some suffix2110 := by decide +kernel

private theorem ok_root_1_2_8_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.r suffix2110 = some suffix2135 := by decide +kernel

private theorem ok_root_1_2_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.r T4_2.l T5_8.r suffix1700 = some suffix2135 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_4.l T3_1.r T4_2.l T5_8.r suffix1701 = some suffix2135
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1708)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1705)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
            · exact ok_root_1_2_8_b21_b0
            · exact ok_root_1_2_8_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1704)
            · exact ok_root_1_2_8_b21_b2
            · exact ok_root_1_2_8_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1706)
            · exact ok_root_1_2_8_b21_b4
            · exact ok_root_1_2_8_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1707)
            · exact ok_root_1_2_8_b21_b6
            · exact ok_root_1_2_8_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1751)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1731)
            · exact ok_root_1_2_8_b21_b8
            · exact ok_root_1_2_8_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1750)
            · exact ok_root_1_2_8_b21_b10
            · exact ok_root_1_2_8_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1752)
            · exact ok_root_1_2_8_b21_b12
            · exact ok_root_1_2_8_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
            · exact ok_root_1_2_8_b21_b14
            · exact ok_root_1_2_8_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1909)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1877)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1788)
            · exact ok_root_1_2_8_b21_b16
            · exact ok_root_1_2_8_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1846)
            · exact ok_root_1_2_8_b21_b18
            · exact ok_root_1_2_8_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
            · exact ok_root_1_2_8_b21_b20
            · exact ok_root_1_2_8_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
            · exact ok_root_1_2_8_b21_b22
            · exact ok_root_1_2_8_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1942)
            · exact ok_root_1_2_8_b21_b24
            · exact ok_root_1_2_8_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2008)
            · exact ok_root_1_2_8_b21_b26
            · exact ok_root_1_2_8_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
            · exact ok_root_1_2_8_b21_b28
            · exact ok_root_1_2_8_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2110)
            · exact ok_root_1_2_8_b21_b30
            · exact ok_root_1_2_8_b21_b31

private theorem ok_root_1_2_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_8.l.v) T1_10.r T2_4.l T3_1.r T4_2.r T5_8.l suffix2135 = some suffix2141 := by decide +kernel

private theorem ok_root_1_2_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_8.r.v) T1_10.r T2_4.l T3_1.r T4_2.r T5_8.r suffix2141 = some suffix2227 := by decide +kernel

private theorem ok_root_1_2_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.l T4_2.l T5_8.l suffix2227 = some suffix2228 := by decide +kernel

private theorem ok_root_1_2_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.l T4_2.l T5_8.r suffix2228 = some suffix2403 := by decide +kernel

private theorem ok_root_1_2_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.l T4_2.r T5_8.l suffix2403 = some suffix2404 := by decide +kernel

private theorem ok_root_1_2_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.l T4_2.r T5_8.r suffix2404 = some suffix2453 := by decide +kernel

private theorem ok_root_1_2_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.r T4_2.l T5_8.l suffix2453 = some suffix2460 := by decide +kernel

private theorem ok_root_1_2_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.r T4_2.l T5_8.r suffix2460 = some suffix2700 := by decide +kernel

private theorem ok_root_1_2_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_8.l.v) T1_10.r T2_4.r T3_1.r T4_2.r T5_8.l suffix2700 = some suffix2701 := by decide +kernel

private theorem ok_root_1_2_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_8.r.v) T1_10.r T2_4.r T3_1.r T4_2.r T5_8.r suffix2701 = some suffix2747 := by decide +kernel

private theorem ok_root_1_2_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_4.v).add T3_1.v).add T4_2.v).add T5_8.v) T1_10 T2_4 T3_1 T4_2 T5_8 suffix908 = some suffix2747 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_4 T3_1 T4_2 T5_8 suffix909 = some suffix2747
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix938)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix933)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
            · exact ok_root_1_2_8_b0
            · exact ok_root_1_2_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix928)
            · exact ok_root_1_2_8_b2
            · exact ok_root_1_2_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
            · exact ok_root_1_2_8_b4
            · exact ok_root_1_2_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
            · exact ok_root_1_2_8_b6
            · exact ok_root_1_2_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix934)
            · exact ok_root_1_2_8_b8
            · exact ok_root_1_2_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix935)
            · exact ok_root_1_2_8_b10
            · exact ok_root_1_2_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix936)
            · exact ok_root_1_2_8_b12
            · exact ok_root_1_2_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix937)
            · exact ok_root_1_2_8_b14
            · exact ok_root_1_2_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1565)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1059)
            · exact ok_root_1_2_8_b16
            · exact ok_root_1_2_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1484)
            · exact ok_root_1_2_8_b18
            · exact ok_root_1_2_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1700)
            · exact ok_root_1_2_8_b20
            · exact ok_root_1_2_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2141)
            · exact ok_root_1_2_8_b22
            · exact ok_root_1_2_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2453)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
            · exact ok_root_1_2_8_b24
            · exact ok_root_1_2_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2404)
            · exact ok_root_1_2_8_b26
            · exact ok_root_1_2_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
            · exact ok_root_1_2_8_b28
            · exact ok_root_1_2_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2701)
            · exact ok_root_1_2_8_b30
            · exact ok_root_1_2_8_b31

private theorem ok_root_1_2_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_10.l T2_4.l T3_1.l T4_2.l T5_9.l suffix2748 = some suffix2749 := by decide +kernel

private theorem ok_root_1_2_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_10.l T2_4.l T3_1.l T4_2.l T5_9.r suffix2749 = some suffix2749 := by decide +kernel

private theorem ok_root_1_2_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_10.l T2_4.l T3_1.l T4_2.r T5_9.l suffix2749 = some suffix2750 := by decide +kernel

private theorem ok_root_1_2_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_10.l T2_4.l T3_1.l T4_2.r T5_9.r suffix2750 = some suffix2750 := by decide +kernel

private theorem ok_root_1_2_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_10.l T2_4.l T3_1.r T4_2.l T5_9.l suffix2750 = some suffix2751 := by decide +kernel

private theorem ok_root_1_2_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_10.l T2_4.l T3_1.r T4_2.l T5_9.r suffix2751 = some suffix2751 := by decide +kernel

private theorem ok_root_1_2_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_10.l T2_4.l T3_1.r T4_2.r T5_9.l suffix2751 = some suffix2752 := by decide +kernel

private theorem ok_root_1_2_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_10.l T2_4.l T3_1.r T4_2.r T5_9.r suffix2752 = some suffix2752 := by decide +kernel

private theorem ok_root_1_2_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_10.l T2_4.r T3_1.l T4_2.l T5_9.l suffix2752 = some suffix2753 := by decide +kernel

private theorem ok_root_1_2_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_10.l T2_4.r T3_1.l T4_2.l T5_9.r suffix2753 = some suffix2753 := by decide +kernel

private theorem ok_root_1_2_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_10.l T2_4.r T3_1.l T4_2.r T5_9.l suffix2753 = some suffix2754 := by decide +kernel

private theorem ok_root_1_2_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_10.l T2_4.r T3_1.l T4_2.r T5_9.r suffix2754 = some suffix2754 := by decide +kernel

private theorem ok_root_1_2_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_10.l T2_4.r T3_1.r T4_2.l T5_9.l suffix2754 = some suffix2755 := by decide +kernel

private theorem ok_root_1_2_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_10.l T2_4.r T3_1.r T4_2.l T5_9.r suffix2755 = some suffix2755 := by decide +kernel

private theorem ok_root_1_2_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_10.l T2_4.r T3_1.r T4_2.r T5_9.l suffix2755 = some suffix2756 := by decide +kernel

private theorem ok_root_1_2_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_10.l T2_4.r T3_1.r T4_2.r T5_9.r suffix2756 = some suffix2756 := by decide +kernel

private theorem ok_root_1_2_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_10.r T2_4.l T3_1.l T4_2.l T5_9.l suffix2756 = some suffix2841 := by decide +kernel

private theorem ok_root_1_2_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_10.r T2_4.l T3_1.l T4_2.l T5_9.r suffix2841 = some suffix2841 := by decide +kernel

private theorem ok_root_1_2_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_10.r T2_4.l T3_1.l T4_2.r T5_9.l suffix2841 = some suffix2884 := by decide +kernel

private theorem ok_root_1_2_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_10.r T2_4.l T3_1.l T4_2.r T5_9.r suffix2884 = some suffix2885 := by decide +kernel

private theorem ok_root_1_2_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_10.r T2_4.l T3_1.r T4_2.l T5_9.l suffix2885 = some suffix2956 := by decide +kernel

private theorem ok_root_1_2_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_10.r T2_4.l T3_1.r T4_2.l T5_9.r suffix2956 = some suffix2956 := by decide +kernel

private theorem ok_root_1_2_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_10.r T2_4.l T3_1.r T4_2.r T5_9.l suffix2956 = some suffix2993 := by decide +kernel

private theorem ok_root_1_2_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_10.r T2_4.l T3_1.r T4_2.r T5_9.r suffix2993 = some suffix2994 := by decide +kernel

private theorem ok_root_1_2_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_10.r T2_4.r T3_1.l T4_2.l T5_9.l suffix2994 = some suffix3154 := by decide +kernel

private theorem ok_root_1_2_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_10.r T2_4.r T3_1.l T4_2.l T5_9.r suffix3154 = some suffix3155 := by decide +kernel

private theorem ok_root_1_2_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_10.r T2_4.r T3_1.l T4_2.r T5_9.l suffix3155 = some suffix3234 := by decide +kernel

private theorem ok_root_1_2_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_10.r T2_4.r T3_1.l T4_2.r T5_9.r suffix3234 = some suffix3235 := by decide +kernel

private theorem ok_root_1_2_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_10.r T2_4.r T3_1.r T4_2.l T5_9.l suffix3235 = some suffix3409 := by decide +kernel

private theorem ok_root_1_2_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_10.r T2_4.r T3_1.r T4_2.l T5_9.r suffix3409 = some suffix3410 := by decide +kernel

private theorem ok_root_1_2_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_10.r T2_4.r T3_1.r T4_2.r T5_9.l suffix3410 = some suffix3502 := by decide +kernel

private theorem ok_root_1_2_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_10.r T2_4.r T3_1.r T4_2.r T5_9.r suffix3502 = some suffix3504 := by decide +kernel

private theorem ok_root_1_2_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_4.v).add T3_1.v).add T4_2.v).add T5_9.v) T1_10 T2_4 T3_1 T4_2 T5_9 suffix2747 = some suffix3504 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_4 T3_1 T4_2 T5_9 suffix2748 = some suffix3504
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2752)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2749)
            · exact ok_root_1_2_9_b0
            · exact ok_root_1_2_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
            · exact ok_root_1_2_9_b2
            · exact ok_root_1_2_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2751)
            · exact ok_root_1_2_9_b4
            · exact ok_root_1_2_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2752)
            · exact ok_root_1_2_9_b6
            · exact ok_root_1_2_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2754)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2753)
            · exact ok_root_1_2_9_b8
            · exact ok_root_1_2_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2754)
            · exact ok_root_1_2_9_b10
            · exact ok_root_1_2_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2755)
            · exact ok_root_1_2_9_b12
            · exact ok_root_1_2_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
            · exact ok_root_1_2_9_b14
            · exact ok_root_1_2_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2994)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
            · exact ok_root_1_2_9_b16
            · exact ok_root_1_2_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2884)
            · exact ok_root_1_2_9_b18
            · exact ok_root_1_2_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2956)
            · exact ok_root_1_2_9_b20
            · exact ok_root_1_2_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2993)
            · exact ok_root_1_2_9_b22
            · exact ok_root_1_2_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3154)
            · exact ok_root_1_2_9_b24
            · exact ok_root_1_2_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
            · exact ok_root_1_2_9_b26
            · exact ok_root_1_2_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
            · exact ok_root_1_2_9_b28
            · exact ok_root_1_2_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
            · exact ok_root_1_2_9_b30
            · exact ok_root_1_2_9_b31

private theorem ok_root_1_2_10 : run_root_1_2 T5_10 suffix3504 = some suffix3505 := by decide +kernel

private theorem ok_root_1_2_11 : run_root_1_2 T5_11 suffix3505 = some suffix3505 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix900 = some suffix3505 := by
  have h12 : allH [] run_root_1_2 suffix3505 = some suffix3505 := rfl
  have h11 := prepend (f := run_root_1_2) ok_root_1_2_11 h12
  have h10 := prepend (f := run_root_1_2) ok_root_1_2_10 h11
  have h9 := prepend (f := run_root_1_2) ok_root_1_2_9 h10
  have h8 := prepend (f := run_root_1_2) ok_root_1_2_8 h9
  have h7 := prepend (f := run_root_1_2) ok_root_1_2_7 h8
  have h6 := prepend (f := run_root_1_2) ok_root_1_2_6 h7
  have h5 := prepend (f := run_root_1_2) ok_root_1_2_5 h6
  have h4 := prepend (f := run_root_1_2) ok_root_1_2_4 h5
  have h3 := prepend (f := run_root_1_2) ok_root_1_2_3 h4
  have h2 := prepend (f := run_root_1_2) ok_root_1_2_2 h3
  have h1 := prepend (f := run_root_1_2) ok_root_1_2_1 h2
  have h0 := prepend (f := run_root_1_2) ok_root_1_2_0 h1
  exact h0

private theorem ok_root_1_3 : run_root_1 T4_3 suffix3505 = some suffix3526 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix3526 = some suffix3529 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix3529 = some suffix3532 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix3532 = some suffix3535 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix3535 = some suffix3536 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix3536 = some suffix3537 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix3537 = some suffix3537 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix3537 = some suffix3537 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix3537 = some suffix3537 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix49 = some suffix3537 := by
  have h12 : allH [] run_root_1 suffix3537 = some suffix3537 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

private theorem ok_root_2 : run_root T3_2 suffix3537 = some suffix3576 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix3576 = some suffix3602 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_4.v).add T3_4.v).add v.v) T1_10 T2_4 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix3602 = some suffix3603 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix3603 = some suffix3711 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix3711 = some suffix3917 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix3917 = some suffix3920 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix3920 = some suffix3920 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix3920 = some suffix3920 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix3920 = some suffix3920 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix3920 = some suffix3920 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix3920 = some suffix3920 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix3920 = some suffix3920 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix3920 = some suffix3920 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix3920 = some suffix3920 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix3602 = some suffix3920 := by
  have h12 : allH [] run_root_4 suffix3920 = some suffix3920 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix3920 = some suffix3946 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix3946 = some suffix3961 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix3961 = some suffix4001 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4001 = some suffix4142 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4142 = some suffix4204 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4204 = some suffix4223 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4223 = some suffix4230 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_4.v) T1_10 T2_4 L3 L4 L5 suffix0 = some suffix4230 := by
  have h12 : allH [] run_root suffix4230 = some suffix4230 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_04

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_10_4 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_4 L3 L4 L5 hs_10_4 = true := by
  rw [Replay10_04.original]
  exact Replay10_04.checked
#print axioms sub2_10_4
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_10_4 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
