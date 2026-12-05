import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell06_05
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_5.v).add v.v) T1_6 T2_5 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix2 = some suffix9 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix9 = some suffix16 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix16 = some suffix42 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix42 = some suffix74 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix74 = some suffix90 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix90 = some suffix109 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix109 = some suffix288 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_5.v).add T3_8.v).add v.v) T1_6 T2_5 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix288 = some suffix288 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix288 = some suffix291 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix291 = some suffix318 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix318 = some suffix338 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix338 = some suffix398 := by decide +kernel

private noncomputable def run_root_8_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_8.v).add T4_5.v).add v.v) T1_6 T2_5 T3_8 T4_5 v

private theorem ok_root_8_5_0 : run_root_8_5 T5_0 suffix398 = some suffix398 := by decide +kernel

private theorem ok_root_8_5_1 : run_root_8_5 T5_1 suffix398 = some suffix398 := by decide +kernel

private theorem ok_root_8_5_2 : run_root_8_5 T5_2 suffix398 = some suffix398 := by decide +kernel

private theorem ok_root_8_5_3 : run_root_8_5 T5_3 suffix398 = some suffix398 := by decide +kernel

private theorem ok_root_8_5_4 : run_root_8_5 T5_4 suffix398 = some suffix398 := by decide +kernel

private theorem ok_root_8_5_5 : run_root_8_5 T5_5 suffix398 = some suffix398 := by decide +kernel

private theorem ok_root_8_5_6 : run_root_8_5 T5_6 suffix398 = some suffix398 := by decide +kernel

private theorem ok_root_8_5_7 : run_root_8_5 T5_7 suffix398 = some suffix399 := by decide +kernel

private theorem ok_root_8_5_8 : run_root_8_5 T5_8 suffix399 = some suffix400 := by decide +kernel

private theorem ok_root_8_5_9 : run_root_8_5 T5_9 suffix400 = some suffix458 := by decide +kernel

private theorem ok_root_8_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_5.l T3_8.l T4_5.l T5_10.l suffix459 = some suffix460 := by decide +kernel

private theorem ok_root_8_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_5.l T3_8.l T4_5.l T5_10.r suffix460 = some suffix461 := by decide +kernel

private theorem ok_root_8_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_5.l T3_8.l T4_5.r T5_10.l suffix461 = some suffix461 := by decide +kernel

private theorem ok_root_8_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_5.l T3_8.l T4_5.r T5_10.r suffix461 = some suffix461 := by decide +kernel

private theorem ok_root_8_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_5.l T3_8.r T4_5.l T5_10.l suffix461 = some suffix462 := by decide +kernel

private theorem ok_root_8_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_5.l T3_8.r T4_5.l T5_10.r suffix462 = some suffix462 := by decide +kernel

private theorem ok_root_8_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_5.l T3_8.r T4_5.r T5_10.l suffix462 = some suffix462 := by decide +kernel

private theorem ok_root_8_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_5.l T3_8.r T4_5.r T5_10.r suffix462 = some suffix462 := by decide +kernel

private theorem ok_root_8_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_5.r T3_8.l T4_5.l T5_10.l suffix462 = some suffix479 := by decide +kernel

private theorem ok_root_8_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_5.r T3_8.l T4_5.l T5_10.r suffix479 = some suffix484 := by decide +kernel

private theorem ok_root_8_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_5.r T3_8.l T4_5.r T5_10.l suffix484 = some suffix485 := by decide +kernel

private theorem ok_root_8_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_5.r T3_8.l T4_5.r T5_10.r suffix485 = some suffix486 := by decide +kernel

private theorem ok_root_8_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.l T2_5.r T3_8.r T4_5.l T5_10.l suffix486 = some suffix493 := by decide +kernel

private theorem ok_root_8_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.l T2_5.r T3_8.r T4_5.l T5_10.r suffix493 = some suffix496 := by decide +kernel

private theorem ok_root_8_5_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.l T2_5.r T3_8.r T4_5.r T5_10.l suffix496 = some suffix497 := by decide +kernel

private theorem ok_root_8_5_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.l T2_5.r T3_8.r T4_5.r T5_10.r suffix497 = some suffix498 := by decide +kernel

private theorem ok_root_8_5_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_5.l T3_8.l T4_5.l T5_10.l suffix498 = some suffix499 := by decide +kernel

private theorem ok_root_8_5_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_5.l T3_8.l T4_5.l T5_10.r suffix499 = some suffix500 := by decide +kernel

private theorem ok_root_8_5_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_5.l T3_8.l T4_5.r T5_10.l suffix500 = some suffix501 := by decide +kernel

private theorem ok_root_8_5_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_5.l T3_8.l T4_5.r T5_10.r suffix501 = some suffix502 := by decide +kernel

private theorem ok_root_8_5_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_5.l T3_8.r T4_5.l T5_10.l suffix502 = some suffix503 := by decide +kernel

private theorem ok_root_8_5_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_5.l T3_8.r T4_5.l T5_10.r suffix503 = some suffix504 := by decide +kernel

private theorem ok_root_8_5_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_5.l T3_8.r T4_5.r T5_10.l suffix504 = some suffix505 := by decide +kernel

private theorem ok_root_8_5_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_5.l T3_8.r T4_5.r T5_10.r suffix505 = some suffix506 := by decide +kernel

private theorem ok_root_8_5_10_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.l.l T4_5.l.l T5_10.l.l suffix507 = some suffix508 := by decide +kernel

private theorem ok_root_8_5_10_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.l.l T4_5.l.l T5_10.l.r suffix508 = some suffix509 := by decide +kernel

private theorem ok_root_8_5_10_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.l.l T4_5.l.r T5_10.l.l suffix509 = some suffix510 := by decide +kernel

private theorem ok_root_8_5_10_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.l.l T4_5.l.r T5_10.l.r suffix510 = some suffix518 := by decide +kernel

private theorem ok_root_8_5_10_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.l.r T4_5.l.l T5_10.l.l suffix518 = some suffix519 := by decide +kernel

private theorem ok_root_8_5_10_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.l.r T4_5.l.l T5_10.l.r suffix519 = some suffix520 := by decide +kernel

private theorem ok_root_8_5_10_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.l.r T4_5.l.r T5_10.l.l suffix520 = some suffix521 := by decide +kernel

private theorem ok_root_8_5_10_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.l.r T4_5.l.r T5_10.l.r suffix521 = some suffix542 := by decide +kernel

private theorem ok_root_8_5_10_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.l.l T4_5.l.l T5_10.l.l suffix542 = some suffix543 := by decide +kernel

private theorem ok_root_8_5_10_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.l.l T4_5.l.l T5_10.l.r suffix543 = some suffix544 := by decide +kernel

private theorem ok_root_8_5_10_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.l.l T4_5.l.r T5_10.l.l suffix544 = some suffix545 := by decide +kernel

private theorem ok_root_8_5_10_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.l.l T4_5.l.r T5_10.l.r suffix545 = some suffix567 := by decide +kernel

private theorem ok_root_8_5_10_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.l.r T4_5.l.l T5_10.l.l suffix567 = some suffix568 := by decide +kernel

private theorem ok_root_8_5_10_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.l.r T4_5.l.l T5_10.l.r suffix568 = some suffix601 := by decide +kernel

private theorem ok_root_8_5_10_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.l.r T4_5.l.r T5_10.l.l suffix601 = some suffix602 := by decide +kernel

private theorem ok_root_8_5_10_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.l.r T4_5.l.r T5_10.l.r suffix602 = some suffix634 := by decide +kernel

private theorem ok_root_8_5_10_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.l.l T4_5.l.l T5_10.l.l suffix634 = some suffix635 := by decide +kernel

private theorem ok_root_8_5_10_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.l.l T4_5.l.l T5_10.l.r suffix635 = some suffix636 := by decide +kernel

private theorem ok_root_8_5_10_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.l.l T4_5.l.r T5_10.l.l suffix636 = some suffix637 := by decide +kernel

private theorem ok_root_8_5_10_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.l.l T4_5.l.r T5_10.l.r suffix637 = some suffix638 := by decide +kernel

private theorem ok_root_8_5_10_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.l.r T4_5.l.l T5_10.l.l suffix638 = some suffix660 := by decide +kernel

private theorem ok_root_8_5_10_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.l.r T4_5.l.l T5_10.l.r suffix660 = some suffix661 := by decide +kernel

private theorem ok_root_8_5_10_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.l.r T4_5.l.r T5_10.l.l suffix661 = some suffix662 := by decide +kernel

private theorem ok_root_8_5_10_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.l.r T4_5.l.r T5_10.l.r suffix662 = some suffix695 := by decide +kernel

private theorem ok_root_8_5_10_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.l.l T4_5.l.l T5_10.l.l suffix695 = some suffix696 := by decide +kernel

private theorem ok_root_8_5_10_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.l.l T4_5.l.l T5_10.l.r suffix696 = some suffix716 := by decide +kernel

private theorem ok_root_8_5_10_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.l.l T4_5.l.r T5_10.l.l suffix716 = some suffix717 := by decide +kernel

private theorem ok_root_8_5_10_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.l.l T4_5.l.r T5_10.l.r suffix717 = some suffix750 := by decide +kernel

private theorem ok_root_8_5_10_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.l.r T4_5.l.l T5_10.l.l suffix750 = some suffix782 := by decide +kernel

private theorem ok_root_8_5_10_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.l.r T4_5.l.l T5_10.l.r suffix782 = some suffix815 := by decide +kernel

private theorem ok_root_8_5_10_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.l.r T4_5.l.r T5_10.l.l suffix815 = some suffix848 := by decide +kernel

private theorem ok_root_8_5_10_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.l.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.l.r T4_5.l.r T5_10.l.r suffix848 = some suffix881 := by decide +kernel

private theorem ok_root_8_5_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_5.r T3_8.l T4_5.l T5_10.l suffix506 = some suffix881 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.r T3_8.l T4_5.l T5_10.l suffix507 = some suffix881
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix508)
            · exact ok_root_8_5_10_b24_b0
            · exact ok_root_8_5_10_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
            · exact ok_root_8_5_10_b24_b2
            · exact ok_root_8_5_10_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix519)
            · exact ok_root_8_5_10_b24_b4
            · exact ok_root_8_5_10_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
            · exact ok_root_8_5_10_b24_b6
            · exact ok_root_8_5_10_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
            · exact ok_root_8_5_10_b24_b8
            · exact ok_root_8_5_10_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
            · exact ok_root_8_5_10_b24_b10
            · exact ok_root_8_5_10_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix568)
            · exact ok_root_8_5_10_b24_b12
            · exact ok_root_8_5_10_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
            · exact ok_root_8_5_10_b24_b14
            · exact ok_root_8_5_10_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
            · exact ok_root_8_5_10_b24_b16
            · exact ok_root_8_5_10_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix637)
            · exact ok_root_8_5_10_b24_b18
            · exact ok_root_8_5_10_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
            · exact ok_root_8_5_10_b24_b20
            · exact ok_root_8_5_10_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
            · exact ok_root_8_5_10_b24_b22
            · exact ok_root_8_5_10_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
            · exact ok_root_8_5_10_b24_b24
            · exact ok_root_8_5_10_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix717)
            · exact ok_root_8_5_10_b24_b26
            · exact ok_root_8_5_10_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix782)
            · exact ok_root_8_5_10_b24_b28
            · exact ok_root_8_5_10_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix848)
            · exact ok_root_8_5_10_b24_b30
            · exact ok_root_8_5_10_b24_b31

private theorem ok_root_8_5_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_5.r T3_8.l T4_5.l T5_10.r suffix881 = some suffix978 := by decide +kernel

private theorem ok_root_8_5_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_5.r T3_8.l T4_5.r T5_10.l suffix978 = some suffix1105 := by decide +kernel

private theorem ok_root_8_5_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_5.r T3_8.l T4_5.r T5_10.r suffix1105 = some suffix1145 := by decide +kernel

private theorem ok_root_8_5_10_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.l suffix1146 = some suffix1147 := by decide +kernel

private theorem ok_root_8_5_10_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.r suffix1147 = some suffix1148 := by decide +kernel

private theorem ok_root_8_5_10_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.l suffix1148 = some suffix1149 := by decide +kernel

private theorem ok_root_8_5_10_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.r suffix1149 = some suffix1150 := by decide +kernel

private theorem ok_root_8_5_10_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.l suffix1150 = some suffix1151 := by decide +kernel

private theorem ok_root_8_5_10_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.r suffix1151 = some suffix1152 := by decide +kernel

private theorem ok_root_8_5_10_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.l suffix1152 = some suffix1153 := by decide +kernel

private theorem ok_root_8_5_10_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.r suffix1153 = some suffix1154 := by decide +kernel

private theorem ok_root_8_5_10_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.l suffix1154 = some suffix1155 := by decide +kernel

private theorem ok_root_8_5_10_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.r suffix1155 = some suffix1186 := by decide +kernel

private theorem ok_root_8_5_10_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.l suffix1186 = some suffix1187 := by decide +kernel

private theorem ok_root_8_5_10_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.r suffix1187 = some suffix1220 := by decide +kernel

private theorem ok_root_8_5_10_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.l suffix1220 = some suffix1221 := by decide +kernel

private theorem ok_root_8_5_10_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.r suffix1221 = some suffix1222 := by decide +kernel

private theorem ok_root_8_5_10_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.l suffix1222 = some suffix1223 := by decide +kernel

private theorem ok_root_8_5_10_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.r suffix1223 = some suffix1224 := by decide +kernel

private theorem ok_root_8_5_10_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.l suffix1224 = some suffix1237 := by decide +kernel

private theorem ok_root_8_5_10_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.r suffix1237 = some suffix1238 := by decide +kernel

private theorem ok_root_8_5_10_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.l suffix1238 = some suffix1267 := by decide +kernel

private theorem ok_root_8_5_10_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.r suffix1267 = some suffix1268 := by decide +kernel

private theorem ok_root_8_5_10_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.l suffix1268 = some suffix1269 := by decide +kernel

private theorem ok_root_8_5_10_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.r suffix1269 = some suffix1270 := by decide +kernel

private theorem ok_root_8_5_10_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.l suffix1270 = some suffix1271 := by decide +kernel

private theorem ok_root_8_5_10_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.r suffix1271 = some suffix1272 := by decide +kernel

private theorem ok_root_8_5_10_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.l suffix1272 = some suffix1301 := by decide +kernel

private theorem ok_root_8_5_10_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.r suffix1301 = some suffix1334 := by decide +kernel

private theorem ok_root_8_5_10_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.l suffix1334 = some suffix1367 := by decide +kernel

private theorem ok_root_8_5_10_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.r suffix1367 = some suffix1400 := by decide +kernel

private theorem ok_root_8_5_10_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.l suffix1400 = some suffix1401 := by decide +kernel

private theorem ok_root_8_5_10_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.r suffix1401 = some suffix1425 := by decide +kernel

private theorem ok_root_8_5_10_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.l suffix1425 = some suffix1450 := by decide +kernel

private theorem ok_root_8_5_10_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.r suffix1450 = some suffix1483 := by decide +kernel

private theorem ok_root_8_5_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_5.r T3_8.r T4_5.l T5_10.l suffix1145 = some suffix1483 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.r T3_8.r T4_5.l T5_10.l suffix1146 = some suffix1483
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1147)
            · exact ok_root_8_5_10_b28_b0
            · exact ok_root_8_5_10_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1149)
            · exact ok_root_8_5_10_b28_b2
            · exact ok_root_8_5_10_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1151)
            · exact ok_root_8_5_10_b28_b4
            · exact ok_root_8_5_10_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1153)
            · exact ok_root_8_5_10_b28_b6
            · exact ok_root_8_5_10_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
            · exact ok_root_8_5_10_b28_b8
            · exact ok_root_8_5_10_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1187)
            · exact ok_root_8_5_10_b28_b10
            · exact ok_root_8_5_10_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
            · exact ok_root_8_5_10_b28_b12
            · exact ok_root_8_5_10_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
            · exact ok_root_8_5_10_b28_b14
            · exact ok_root_8_5_10_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1272)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
            · exact ok_root_8_5_10_b28_b16
            · exact ok_root_8_5_10_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
            · exact ok_root_8_5_10_b28_b18
            · exact ok_root_8_5_10_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1269)
            · exact ok_root_8_5_10_b28_b20
            · exact ok_root_8_5_10_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1271)
            · exact ok_root_8_5_10_b28_b22
            · exact ok_root_8_5_10_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1301)
            · exact ok_root_8_5_10_b28_b24
            · exact ok_root_8_5_10_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
            · exact ok_root_8_5_10_b28_b26
            · exact ok_root_8_5_10_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
            · exact ok_root_8_5_10_b28_b28
            · exact ok_root_8_5_10_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
            · exact ok_root_8_5_10_b28_b30
            · exact ok_root_8_5_10_b28_b31

private theorem ok_root_8_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_5.r T3_8.r T4_5.l T5_10.r suffix1483 = some suffix1617 := by decide +kernel

private theorem ok_root_8_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_5.r T3_8.r T4_5.r T5_10.l suffix1617 = some suffix1745 := by decide +kernel

private theorem ok_root_8_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_5.r T3_8.r T4_5.r T5_10.r suffix1745 = some suffix1826 := by decide +kernel

private theorem ok_root_8_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_8.v).add T4_5.v).add T5_10.v) T1_6 T2_5 T3_8 T4_5 T5_10 suffix458 = some suffix1826 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_5 T3_8 T4_5 T5_10 suffix459 = some suffix1826
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix498)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix462)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix460)
            · exact ok_root_8_5_10_b0
            · exact ok_root_8_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix461)
            · exact ok_root_8_5_10_b2
            · exact ok_root_8_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix462)
            · exact ok_root_8_5_10_b4
            · exact ok_root_8_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix462)
            · exact ok_root_8_5_10_b6
            · exact ok_root_8_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix479)
            · exact ok_root_8_5_10_b8
            · exact ok_root_8_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix485)
            · exact ok_root_8_5_10_b10
            · exact ok_root_8_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
            · exact ok_root_8_5_10_b12
            · exact ok_root_8_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix497)
            · exact ok_root_8_5_10_b14
            · exact ok_root_8_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix506)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
            · exact ok_root_8_5_10_b16
            · exact ok_root_8_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
            · exact ok_root_8_5_10_b18
            · exact ok_root_8_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
            · exact ok_root_8_5_10_b20
            · exact ok_root_8_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix505)
            · exact ok_root_8_5_10_b22
            · exact ok_root_8_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix881)
            · exact ok_root_8_5_10_b24
            · exact ok_root_8_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
            · exact ok_root_8_5_10_b26
            · exact ok_root_8_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1483)
            · exact ok_root_8_5_10_b28
            · exact ok_root_8_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1745)
            · exact ok_root_8_5_10_b30
            · exact ok_root_8_5_10_b31

private theorem ok_root_8_5_11 : run_root_8_5 T5_11 suffix1826 = some suffix1830 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix398 = some suffix1830 := by
  have h12 : allH [] run_root_8_5 suffix1830 = some suffix1830 := rfl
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

private theorem ok_root_8_6 : run_root_8 T4_6 suffix1830 = some suffix1835 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix1835 = some suffix1835 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix1835 = some suffix1835 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix1835 = some suffix1835 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix1835 = some suffix1837 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix1837 = some suffix1839 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix288 = some suffix1839 := by
  have h12 : allH [] run_root_8 suffix1839 = some suffix1839 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_5.v).add T3_9.v).add v.v) T1_6 T2_5 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix1839 = some suffix1841 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix1841 = some suffix1841 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix1841 = some suffix1843 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix1843 = some suffix1845 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix1845 = some suffix1848 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix1848 = some suffix1931 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix1931 = some suffix1933 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix1933 = some suffix1933 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix1933 = some suffix1933 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix1933 = some suffix1937 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix1937 = some suffix2069 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix2069 = some suffix2214 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix1839 = some suffix2214 := by
  have h12 : allH [] run_root_9 suffix2214 = some suffix2214 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_5.v).add T3_10.v).add v.v) T1_6 T2_5 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix2214 = some suffix2226 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix2226 = some suffix2229 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix2229 = some suffix2232 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix2232 = some suffix2232 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix2232 = some suffix2232 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix2232 = some suffix2232 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix2232 = some suffix2233 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix2233 = some suffix2235 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix2235 = some suffix2237 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix2237 = some suffix2241 := by decide +kernel

private noncomputable def run_root_10_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_10.v).add T4_10.v).add v.v) T1_6 T2_5 T3_10 T4_10 v

private theorem ok_root_10_10_0 : run_root_10_10 T5_0 suffix2241 = some suffix2241 := by decide +kernel

private theorem ok_root_10_10_1 : run_root_10_10 T5_1 suffix2241 = some suffix2241 := by decide +kernel

private theorem ok_root_10_10_2 : run_root_10_10 T5_2 suffix2241 = some suffix2241 := by decide +kernel

private theorem ok_root_10_10_3 : run_root_10_10 T5_3 suffix2241 = some suffix2241 := by decide +kernel

private theorem ok_root_10_10_4 : run_root_10_10 T5_4 suffix2241 = some suffix2241 := by decide +kernel

private theorem ok_root_10_10_5 : run_root_10_10 T5_5 suffix2241 = some suffix2241 := by decide +kernel

private theorem ok_root_10_10_6 : run_root_10_10 T5_6 suffix2241 = some suffix2241 := by decide +kernel

private theorem ok_root_10_10_7 : run_root_10_10 T5_7 suffix2241 = some suffix2296 := by decide +kernel

private theorem ok_root_10_10_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.l T4_10.l T5_8.l suffix2297 = some suffix2313 := by decide +kernel

private theorem ok_root_10_10_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.l T4_10.l T5_8.r suffix2313 = some suffix2318 := by decide +kernel

private theorem ok_root_10_10_8_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.l T3_10.l.l T4_10.r.l T5_8.l.l suffix2319 = some suffix2320 := by decide +kernel

private theorem ok_root_10_10_8_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.l T3_10.l.l T4_10.r.l T5_8.l.r suffix2320 = some suffix2321 := by decide +kernel

private theorem ok_root_10_10_8_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.l T3_10.l.l T4_10.r.r T5_8.l.l suffix2321 = some suffix2322 := by decide +kernel

private theorem ok_root_10_10_8_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.l T3_10.l.l T4_10.r.r T5_8.l.r suffix2322 = some suffix2323 := by decide +kernel

private theorem ok_root_10_10_8_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.l T3_10.l.r T4_10.r.l T5_8.l.l suffix2323 = some suffix2324 := by decide +kernel

private theorem ok_root_10_10_8_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.l T3_10.l.r T4_10.r.l T5_8.l.r suffix2324 = some suffix2325 := by decide +kernel

private theorem ok_root_10_10_8_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.l T3_10.l.r T4_10.r.r T5_8.l.l suffix2325 = some suffix2326 := by decide +kernel

private theorem ok_root_10_10_8_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.l T3_10.l.r T4_10.r.r T5_8.l.r suffix2326 = some suffix2327 := by decide +kernel

private theorem ok_root_10_10_8_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.r T3_10.l.l T4_10.r.l T5_8.l.l suffix2327 = some suffix2328 := by decide +kernel

private theorem ok_root_10_10_8_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.r T3_10.l.l T4_10.r.l T5_8.l.r suffix2328 = some suffix2333 := by decide +kernel

private theorem ok_root_10_10_8_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.r T3_10.l.l T4_10.r.r T5_8.l.l suffix2333 = some suffix2334 := by decide +kernel

private theorem ok_root_10_10_8_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.r T3_10.l.l T4_10.r.r T5_8.l.r suffix2334 = some suffix2335 := by decide +kernel

private theorem ok_root_10_10_8_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.r T3_10.l.r T4_10.r.l T5_8.l.l suffix2335 = some suffix2336 := by decide +kernel

private theorem ok_root_10_10_8_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.r T3_10.l.r T4_10.r.l T5_8.l.r suffix2336 = some suffix2337 := by decide +kernel

private theorem ok_root_10_10_8_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.l T2_5.l.r T3_10.l.r T4_10.r.r T5_8.l.l suffix2337 = some suffix2338 := by decide +kernel

private theorem ok_root_10_10_8_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.l T2_5.l.r T3_10.l.r T4_10.r.r T5_8.l.r suffix2338 = some suffix2339 := by decide +kernel

private theorem ok_root_10_10_8_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.l T3_10.l.l T4_10.r.l T5_8.l.l suffix2339 = some suffix2340 := by decide +kernel

private theorem ok_root_10_10_8_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.l T3_10.l.l T4_10.r.l T5_8.l.r suffix2340 = some suffix2341 := by decide +kernel

private theorem ok_root_10_10_8_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.l T3_10.l.l T4_10.r.r T5_8.l.l suffix2341 = some suffix2342 := by decide +kernel

private theorem ok_root_10_10_8_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.l T3_10.l.l T4_10.r.r T5_8.l.r suffix2342 = some suffix2375 := by decide +kernel

private theorem ok_root_10_10_8_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.l T3_10.l.r T4_10.r.l T5_8.l.l suffix2375 = some suffix2376 := by decide +kernel

private theorem ok_root_10_10_8_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.l T3_10.l.r T4_10.r.l T5_8.l.r suffix2376 = some suffix2377 := by decide +kernel

private theorem ok_root_10_10_8_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.l T3_10.l.r T4_10.r.r T5_8.l.l suffix2377 = some suffix2378 := by decide +kernel

private theorem ok_root_10_10_8_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.l T3_10.l.r T4_10.r.r T5_8.l.r suffix2378 = some suffix2403 := by decide +kernel

private theorem ok_root_10_10_8_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.r T3_10.l.l T4_10.r.l T5_8.l.l suffix2403 = some suffix2404 := by decide +kernel

private theorem ok_root_10_10_8_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.r T3_10.l.l T4_10.r.l T5_8.l.r suffix2404 = some suffix2433 := by decide +kernel

private theorem ok_root_10_10_8_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.r T3_10.l.l T4_10.r.r T5_8.l.l suffix2433 = some suffix2466 := by decide +kernel

private theorem ok_root_10_10_8_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.r T3_10.l.l T4_10.r.r T5_8.l.r suffix2466 = some suffix2499 := by decide +kernel

private theorem ok_root_10_10_8_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.r T3_10.l.r T4_10.r.l T5_8.l.l suffix2499 = some suffix2500 := by decide +kernel

private theorem ok_root_10_10_8_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.r T3_10.l.r T4_10.r.l T5_8.l.r suffix2500 = some suffix2524 := by decide +kernel

private theorem ok_root_10_10_8_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.l.r T2_5.l.r T3_10.l.r T4_10.r.r T5_8.l.l suffix2524 = some suffix2552 := by decide +kernel

private theorem ok_root_10_10_8_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.l.r T2_5.l.r T3_10.l.r T4_10.r.r T5_8.l.r suffix2552 = some suffix2585 := by decide +kernel

private theorem ok_root_10_10_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.l T4_10.r T5_8.l suffix2318 = some suffix2585 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_5.l T3_10.l T4_10.r T5_8.l suffix2319 = some suffix2585
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
            · exact ok_root_10_10_8_b2_b0
            · exact ok_root_10_10_8_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2322)
            · exact ok_root_10_10_8_b2_b2
            · exact ok_root_10_10_8_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2324)
            · exact ok_root_10_10_8_b2_b4
            · exact ok_root_10_10_8_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2326)
            · exact ok_root_10_10_8_b2_b6
            · exact ok_root_10_10_8_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_10_10_8_b2_b8
            · exact ok_root_10_10_8_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
            · exact ok_root_10_10_8_b2_b10
            · exact ok_root_10_10_8_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
            · exact ok_root_10_10_8_b2_b12
            · exact ok_root_10_10_8_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2338)
            · exact ok_root_10_10_8_b2_b14
            · exact ok_root_10_10_8_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2403)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
            · exact ok_root_10_10_8_b2_b16
            · exact ok_root_10_10_8_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2342)
            · exact ok_root_10_10_8_b2_b18
            · exact ok_root_10_10_8_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2376)
            · exact ok_root_10_10_8_b2_b20
            · exact ok_root_10_10_8_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2378)
            · exact ok_root_10_10_8_b2_b22
            · exact ok_root_10_10_8_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2404)
            · exact ok_root_10_10_8_b2_b24
            · exact ok_root_10_10_8_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2466)
            · exact ok_root_10_10_8_b2_b26
            · exact ok_root_10_10_8_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2500)
            · exact ok_root_10_10_8_b2_b28
            · exact ok_root_10_10_8_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2552)
            · exact ok_root_10_10_8_b2_b30
            · exact ok_root_10_10_8_b2_b31

private theorem ok_root_10_10_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.l T4_10.r T5_8.r suffix2585 = some suffix2730 := by decide +kernel

private theorem ok_root_10_10_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.r T4_10.l T5_8.l suffix2730 = some suffix2731 := by decide +kernel

private theorem ok_root_10_10_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.r T4_10.l T5_8.r suffix2731 = some suffix2732 := by decide +kernel

private theorem ok_root_10_10_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.r T4_10.r T5_8.l suffix2732 = some suffix2741 := by decide +kernel

private theorem ok_root_10_10_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.r T4_10.r T5_8.r suffix2741 = some suffix2748 := by decide +kernel

private theorem ok_root_10_10_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.l T4_10.l T5_8.l suffix2748 = some suffix2749 := by decide +kernel

private theorem ok_root_10_10_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.l T4_10.l T5_8.r suffix2749 = some suffix2750 := by decide +kernel

private theorem ok_root_10_10_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.l T4_10.r T5_8.l suffix2750 = some suffix2908 := by decide +kernel

private theorem ok_root_10_10_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.l T4_10.r T5_8.r suffix2908 = some suffix2953 := by decide +kernel

private theorem ok_root_10_10_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.r T4_10.l T5_8.l suffix2953 = some suffix2954 := by decide +kernel

private theorem ok_root_10_10_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.r T4_10.l T5_8.r suffix2954 = some suffix2954 := by decide +kernel

private theorem ok_root_10_10_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.r T4_10.r T5_8.l suffix2954 = some suffix2961 := by decide +kernel

private theorem ok_root_10_10_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.r T4_10.r T5_8.r suffix2961 = some suffix2973 := by decide +kernel

private theorem ok_root_10_10_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.l T4_10.l T5_8.l suffix2973 = some suffix2980 := by decide +kernel

private theorem ok_root_10_10_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.r T2_5.l T3_10.l T4_10.l T5_8.r suffix2980 = some suffix2981 := by decide +kernel

private theorem ok_root_10_10_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.l T4_10.r T5_8.l suffix2981 = some suffix3223 := by decide +kernel

private theorem ok_root_10_10_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_10.r.l T5_8.r.l suffix3224 = some suffix3225 := by decide +kernel

private theorem ok_root_10_10_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_10.r.l T5_8.r.r suffix3225 = some suffix3226 := by decide +kernel

private theorem ok_root_10_10_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_10.r.r T5_8.r.l suffix3226 = some suffix3259 := by decide +kernel

private theorem ok_root_10_10_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_10.r.r T5_8.r.r suffix3259 = some suffix3269 := by decide +kernel

private theorem ok_root_10_10_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_10.r.l T5_8.r.l suffix3269 = some suffix3270 := by decide +kernel

private theorem ok_root_10_10_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_10.r.l T5_8.r.r suffix3270 = some suffix3271 := by decide +kernel

private theorem ok_root_10_10_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_10.r.r T5_8.r.l suffix3271 = some suffix3304 := by decide +kernel

private theorem ok_root_10_10_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_10.r.r T5_8.r.r suffix3304 = some suffix3323 := by decide +kernel

private theorem ok_root_10_10_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_10.r.l T5_8.r.l suffix3323 = some suffix3338 := by decide +kernel

private theorem ok_root_10_10_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_10.r.l T5_8.r.r suffix3338 = some suffix3339 := by decide +kernel

private theorem ok_root_10_10_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_10.r.r T5_8.r.l suffix3339 = some suffix3372 := by decide +kernel

private theorem ok_root_10_10_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_10.r.r T5_8.r.r suffix3372 = some suffix3387 := by decide +kernel

private theorem ok_root_10_10_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_10.r.l T5_8.r.l suffix3387 = some suffix3388 := by decide +kernel

private theorem ok_root_10_10_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_10.r.l T5_8.r.r suffix3388 = some suffix3389 := by decide +kernel

private theorem ok_root_10_10_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_10.r.r T5_8.r.l suffix3389 = some suffix3422 := by decide +kernel

private theorem ok_root_10_10_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_10.r.r T5_8.r.r suffix3422 = some suffix3451 := by decide +kernel

private theorem ok_root_10_10_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_10.r.l T5_8.r.l suffix3451 = some suffix3452 := by decide +kernel

private theorem ok_root_10_10_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_10.r.l T5_8.r.r suffix3452 = some suffix3452 := by decide +kernel

private theorem ok_root_10_10_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_10.r.r T5_8.r.l suffix3452 = some suffix3453 := by decide +kernel

private theorem ok_root_10_10_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_10.r.r T5_8.r.r suffix3453 = some suffix3454 := by decide +kernel

private theorem ok_root_10_10_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_10.r.l T5_8.r.l suffix3454 = some suffix3455 := by decide +kernel

private theorem ok_root_10_10_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_10.r.l T5_8.r.r suffix3455 = some suffix3456 := by decide +kernel

private theorem ok_root_10_10_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_10.r.r T5_8.r.l suffix3456 = some suffix3457 := by decide +kernel

private theorem ok_root_10_10_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_10.r.r T5_8.r.r suffix3457 = some suffix3458 := by decide +kernel

private theorem ok_root_10_10_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_10.r.l T5_8.r.l suffix3458 = some suffix3459 := by decide +kernel

private theorem ok_root_10_10_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_10.r.l T5_8.r.r suffix3459 = some suffix3460 := by decide +kernel

private theorem ok_root_10_10_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_10.r.r T5_8.r.l suffix3460 = some suffix3461 := by decide +kernel

private theorem ok_root_10_10_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_10.r.r T5_8.r.r suffix3461 = some suffix3462 := by decide +kernel

private theorem ok_root_10_10_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_10.r.l T5_8.r.l suffix3462 = some suffix3463 := by decide +kernel

private theorem ok_root_10_10_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_10.r.l T5_8.r.r suffix3463 = some suffix3464 := by decide +kernel

private theorem ok_root_10_10_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_10.r.r T5_8.r.l suffix3464 = some suffix3497 := by decide +kernel

private theorem ok_root_10_10_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_10.r.r T5_8.r.r suffix3497 = some suffix3526 := by decide +kernel

private theorem ok_root_10_10_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.r T2_5.l T3_10.l T4_10.r T5_8.r suffix3223 = some suffix3526 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.l T3_10.l T4_10.r T5_8.r suffix3224 = some suffix3526
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3451)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3269)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
            · exact ok_root_10_10_8_b19_b0
            · exact ok_root_10_10_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3259)
            · exact ok_root_10_10_8_b19_b2
            · exact ok_root_10_10_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
            · exact ok_root_10_10_8_b19_b4
            · exact ok_root_10_10_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
            · exact ok_root_10_10_8_b19_b6
            · exact ok_root_10_10_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3338)
            · exact ok_root_10_10_8_b19_b8
            · exact ok_root_10_10_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3372)
            · exact ok_root_10_10_8_b19_b10
            · exact ok_root_10_10_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3388)
            · exact ok_root_10_10_8_b19_b12
            · exact ok_root_10_10_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3422)
            · exact ok_root_10_10_8_b19_b14
            · exact ok_root_10_10_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3458)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3454)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3452)
            · exact ok_root_10_10_8_b19_b16
            · exact ok_root_10_10_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3453)
            · exact ok_root_10_10_8_b19_b18
            · exact ok_root_10_10_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3455)
            · exact ok_root_10_10_8_b19_b20
            · exact ok_root_10_10_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3457)
            · exact ok_root_10_10_8_b19_b22
            · exact ok_root_10_10_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3459)
            · exact ok_root_10_10_8_b19_b24
            · exact ok_root_10_10_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3461)
            · exact ok_root_10_10_8_b19_b26
            · exact ok_root_10_10_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3463)
            · exact ok_root_10_10_8_b19_b28
            · exact ok_root_10_10_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3497)
            · exact ok_root_10_10_8_b19_b30
            · exact ok_root_10_10_8_b19_b31

private theorem ok_root_10_10_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.r T4_10.l T5_8.l suffix3526 = some suffix3527 := by decide +kernel

private theorem ok_root_10_10_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.r T2_5.l T3_10.r T4_10.l T5_8.r suffix3527 = some suffix3528 := by decide +kernel

private theorem ok_root_10_10_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.r T4_10.r T5_8.l suffix3528 = some suffix3562 := by decide +kernel

private theorem ok_root_10_10_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.r T2_5.l T3_10.r T4_10.r T5_8.r suffix3562 = some suffix3647 := by decide +kernel

private theorem ok_root_10_10_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.r T2_5.r T3_10.l T4_10.l T5_8.l suffix3647 = some suffix3648 := by decide +kernel

private theorem ok_root_10_10_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.r T2_5.r T3_10.l T4_10.l T5_8.r suffix3648 = some suffix3649 := by decide +kernel

private theorem ok_root_10_10_8_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_10.r.l T5_8.l.l suffix3650 = some suffix3651 := by decide +kernel

private theorem ok_root_10_10_8_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_10.r.l T5_8.l.r suffix3651 = some suffix3652 := by decide +kernel

private theorem ok_root_10_10_8_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_10.r.r T5_8.l.l suffix3652 = some suffix3684 := by decide +kernel

private theorem ok_root_10_10_8_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_10.r.r T5_8.l.r suffix3684 = some suffix3717 := by decide +kernel

private theorem ok_root_10_10_8_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_10.r.l T5_8.l.l suffix3717 = some suffix3723 := by decide +kernel

private theorem ok_root_10_10_8_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_10.r.l T5_8.l.r suffix3723 = some suffix3739 := by decide +kernel

private theorem ok_root_10_10_8_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_10.r.r T5_8.l.l suffix3739 = some suffix3769 := by decide +kernel

private theorem ok_root_10_10_8_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_10.r.r T5_8.l.r suffix3769 = some suffix3802 := by decide +kernel

private theorem ok_root_10_10_8_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_10.r.l T5_8.l.l suffix3802 = some suffix3803 := by decide +kernel

private theorem ok_root_10_10_8_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_10.r.l T5_8.l.r suffix3803 = some suffix3804 := by decide +kernel

private theorem ok_root_10_10_8_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_10.r.r T5_8.l.l suffix3804 = some suffix3805 := by decide +kernel

private theorem ok_root_10_10_8_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_10.r.r T5_8.l.r suffix3805 = some suffix3829 := by decide +kernel

private theorem ok_root_10_10_8_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_10.r.l T5_8.l.l suffix3829 = some suffix3830 := by decide +kernel

private theorem ok_root_10_10_8_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_10.r.l T5_8.l.r suffix3830 = some suffix3831 := by decide +kernel

private theorem ok_root_10_10_8_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_10.r.r T5_8.l.l suffix3831 = some suffix3847 := by decide +kernel

private theorem ok_root_10_10_8_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_10.r.r T5_8.l.r suffix3847 = some suffix3872 := by decide +kernel

private theorem ok_root_10_10_8_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_10.r.l T5_8.l.l suffix3872 = some suffix3873 := by decide +kernel

private theorem ok_root_10_10_8_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_10.r.l T5_8.l.r suffix3873 = some suffix3874 := by decide +kernel

private theorem ok_root_10_10_8_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_10.r.r T5_8.l.l suffix3874 = some suffix3875 := by decide +kernel

private theorem ok_root_10_10_8_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_10.r.r T5_8.l.r suffix3875 = some suffix3876 := by decide +kernel

private theorem ok_root_10_10_8_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_10.r.l T5_8.l.l suffix3876 = some suffix3876 := by decide +kernel

private theorem ok_root_10_10_8_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_10.r.l T5_8.l.r suffix3876 = some suffix3877 := by decide +kernel

private theorem ok_root_10_10_8_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_10.r.r T5_8.l.l suffix3877 = some suffix3888 := by decide +kernel

private theorem ok_root_10_10_8_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_10.r.r T5_8.l.r suffix3888 = some suffix3919 := by decide +kernel

private theorem ok_root_10_10_8_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_10.r.l T5_8.l.l suffix3919 = some suffix3919 := by decide +kernel

private theorem ok_root_10_10_8_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_10.r.l T5_8.l.r suffix3919 = some suffix3919 := by decide +kernel

private theorem ok_root_10_10_8_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_10.r.r T5_8.l.l suffix3919 = some suffix3920 := by decide +kernel

private theorem ok_root_10_10_8_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_10.r.r T5_8.l.r suffix3920 = some suffix3921 := by decide +kernel

private theorem ok_root_10_10_8_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_10.r.l T5_8.l.l suffix3921 = some suffix3921 := by decide +kernel

private theorem ok_root_10_10_8_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_10.r.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_10.r.l T5_8.l.r suffix3921 = some suffix3921 := by decide +kernel

private theorem ok_root_10_10_8_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_10.r.r T5_8.l.l suffix3921 = some suffix3926 := by decide +kernel

private theorem ok_root_10_10_8_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_10.r.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_10.r.r T5_8.l.r suffix3926 = some suffix3946 := by decide +kernel

private theorem ok_root_10_10_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.r T2_5.r T3_10.l T4_10.r T5_8.l suffix3649 = some suffix3946 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.r T3_10.l T4_10.r T5_8.l suffix3650 = some suffix3946
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3802)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
            · exact ok_root_10_10_8_b26_b0
            · exact ok_root_10_10_8_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3684)
            · exact ok_root_10_10_8_b26_b2
            · exact ok_root_10_10_8_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3723)
            · exact ok_root_10_10_8_b26_b4
            · exact ok_root_10_10_8_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3769)
            · exact ok_root_10_10_8_b26_b6
            · exact ok_root_10_10_8_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3803)
            · exact ok_root_10_10_8_b26_b8
            · exact ok_root_10_10_8_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3805)
            · exact ok_root_10_10_8_b26_b10
            · exact ok_root_10_10_8_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3830)
            · exact ok_root_10_10_8_b26_b12
            · exact ok_root_10_10_8_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3847)
            · exact ok_root_10_10_8_b26_b14
            · exact ok_root_10_10_8_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3919)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
            · exact ok_root_10_10_8_b26_b16
            · exact ok_root_10_10_8_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3875)
            · exact ok_root_10_10_8_b26_b18
            · exact ok_root_10_10_8_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3876)
            · exact ok_root_10_10_8_b26_b20
            · exact ok_root_10_10_8_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3888)
            · exact ok_root_10_10_8_b26_b22
            · exact ok_root_10_10_8_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3921)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3919)
            · exact ok_root_10_10_8_b26_b24
            · exact ok_root_10_10_8_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3920)
            · exact ok_root_10_10_8_b26_b26
            · exact ok_root_10_10_8_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3921)
            · exact ok_root_10_10_8_b26_b28
            · exact ok_root_10_10_8_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3926)
            · exact ok_root_10_10_8_b26_b30
            · exact ok_root_10_10_8_b26_b31

private theorem ok_root_10_10_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.r T2_5.r T3_10.l T4_10.r T5_8.r suffix3946 = some suffix4191 := by decide +kernel

private theorem ok_root_10_10_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.r T2_5.r T3_10.r T4_10.l T5_8.l suffix4191 = some suffix4191 := by decide +kernel

private theorem ok_root_10_10_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.r T2_5.r T3_10.r T4_10.l T5_8.r suffix4191 = some suffix4192 := by decide +kernel

private theorem ok_root_10_10_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.r T2_5.r T3_10.r T4_10.r T5_8.l suffix4192 = some suffix4257 := by decide +kernel

private theorem ok_root_10_10_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.r T2_5.r T3_10.r T4_10.r T5_8.r suffix4257 = some suffix4370 := by decide +kernel

private theorem ok_root_10_10_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_10.v).add T4_10.v).add T5_8.v) T1_6 T2_5 T3_10 T4_10 T5_8 suffix2296 = some suffix4370 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_5 T3_10 T4_10 T5_8 suffix2297 = some suffix4370
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2973)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2748)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
            · exact ok_root_10_10_8_b0
            · exact ok_root_10_10_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
            · exact ok_root_10_10_8_b2
            · exact ok_root_10_10_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2731)
            · exact ok_root_10_10_8_b4
            · exact ok_root_10_10_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
            · exact ok_root_10_10_8_b6
            · exact ok_root_10_10_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2749)
            · exact ok_root_10_10_8_b8
            · exact ok_root_10_10_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2908)
            · exact ok_root_10_10_8_b10
            · exact ok_root_10_10_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2954)
            · exact ok_root_10_10_8_b12
            · exact ok_root_10_10_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2961)
            · exact ok_root_10_10_8_b14
            · exact ok_root_10_10_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3647)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2980)
            · exact ok_root_10_10_8_b16
            · exact ok_root_10_10_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3223)
            · exact ok_root_10_10_8_b18
            · exact ok_root_10_10_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3527)
            · exact ok_root_10_10_8_b20
            · exact ok_root_10_10_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3562)
            · exact ok_root_10_10_8_b22
            · exact ok_root_10_10_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3648)
            · exact ok_root_10_10_8_b24
            · exact ok_root_10_10_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3946)
            · exact ok_root_10_10_8_b26
            · exact ok_root_10_10_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4191)
            · exact ok_root_10_10_8_b28
            · exact ok_root_10_10_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4257)
            · exact ok_root_10_10_8_b30
            · exact ok_root_10_10_8_b31

private theorem ok_root_10_10_9 : run_root_10_10 T5_9 suffix4370 = some suffix4399 := by decide +kernel

private theorem ok_root_10_10_10 : run_root_10_10 T5_10 suffix4399 = some suffix4399 := by decide +kernel

private theorem ok_root_10_10_11 : run_root_10_10 T5_11 suffix4399 = some suffix4399 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix2241 = some suffix4399 := by
  have h12 : allH [] run_root_10_10 suffix4399 = some suffix4399 := rfl
  have h11 := prepend (f := run_root_10_10) ok_root_10_10_11 h12
  have h10 := prepend (f := run_root_10_10) ok_root_10_10_10 h11
  have h9 := prepend (f := run_root_10_10) ok_root_10_10_9 h10
  have h8 := prepend (f := run_root_10_10) ok_root_10_10_8 h9
  have h7 := prepend (f := run_root_10_10) ok_root_10_10_7 h8
  have h6 := prepend (f := run_root_10_10) ok_root_10_10_6 h7
  have h5 := prepend (f := run_root_10_10) ok_root_10_10_5 h6
  have h4 := prepend (f := run_root_10_10) ok_root_10_10_4 h5
  have h3 := prepend (f := run_root_10_10) ok_root_10_10_3 h4
  have h2 := prepend (f := run_root_10_10) ok_root_10_10_2 h3
  have h1 := prepend (f := run_root_10_10) ok_root_10_10_1 h2
  have h0 := prepend (f := run_root_10_10) ok_root_10_10_0 h1
  exact h0

private noncomputable def run_root_10_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_10.v).add T4_11.v).add v.v) T1_6 T2_5 T3_10 T4_11 v

private theorem ok_root_10_11_0 : run_root_10_11 T5_0 suffix4399 = some suffix4399 := by decide +kernel

private theorem ok_root_10_11_1 : run_root_10_11 T5_1 suffix4399 = some suffix4399 := by decide +kernel

private theorem ok_root_10_11_2 : run_root_10_11 T5_2 suffix4399 = some suffix4399 := by decide +kernel

private theorem ok_root_10_11_3 : run_root_10_11 T5_3 suffix4399 = some suffix4399 := by decide +kernel

private theorem ok_root_10_11_4 : run_root_10_11 T5_4 suffix4399 = some suffix4399 := by decide +kernel

private theorem ok_root_10_11_5 : run_root_10_11 T5_5 suffix4399 = some suffix4399 := by decide +kernel

private theorem ok_root_10_11_6 : run_root_10_11 T5_6 suffix4399 = some suffix4400 := by decide +kernel

private theorem ok_root_10_11_7 : run_root_10_11 T5_7 suffix4400 = some suffix4453 := by decide +kernel

private theorem ok_root_10_11_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.l T4_11.l T5_8.l suffix4454 = some suffix4548 := by decide +kernel

private theorem ok_root_10_11_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.l T4_11.l T5_8.r suffix4548 = some suffix4650 := by decide +kernel

private theorem ok_root_10_11_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.l T4_11.r T5_8.l suffix4650 = some suffix4651 := by decide +kernel

private theorem ok_root_10_11_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.l T4_11.r T5_8.r suffix4651 = some suffix4652 := by decide +kernel

private theorem ok_root_10_11_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.r T4_11.l T5_8.l suffix4652 = some suffix4657 := by decide +kernel

private theorem ok_root_10_11_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.r T4_11.l T5_8.r suffix4657 = some suffix4667 := by decide +kernel

private theorem ok_root_10_11_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.r T4_11.r T5_8.l suffix4667 = some suffix4667 := by decide +kernel

private theorem ok_root_10_11_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.r T4_11.r T5_8.r suffix4667 = some suffix4668 := by decide +kernel

private theorem ok_root_10_11_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.l T4_11.l T5_8.l suffix4668 = some suffix4790 := by decide +kernel

private theorem ok_root_10_11_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.l T4_11.l T5_8.r suffix4790 = some suffix4869 := by decide +kernel

private theorem ok_root_10_11_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.l T4_11.r T5_8.l suffix4869 = some suffix4872 := by decide +kernel

private theorem ok_root_10_11_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.l T4_11.r T5_8.r suffix4872 = some suffix4873 := by decide +kernel

private theorem ok_root_10_11_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.r T4_11.l T5_8.l suffix4873 = some suffix4882 := by decide +kernel

private theorem ok_root_10_11_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.r T4_11.l T5_8.r suffix4882 = some suffix4892 := by decide +kernel

private theorem ok_root_10_11_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.r T4_11.r T5_8.l suffix4892 = some suffix4893 := by decide +kernel

private theorem ok_root_10_11_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.r T4_11.r T5_8.r suffix4893 = some suffix4894 := by decide +kernel

private theorem ok_root_10_11_8_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.l.l suffix4895 = some suffix4896 := by decide +kernel

private theorem ok_root_10_11_8_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.l.r suffix4896 = some suffix4897 := by decide +kernel

private theorem ok_root_10_11_8_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.l.l suffix4897 = some suffix4898 := by decide +kernel

private theorem ok_root_10_11_8_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.l.r suffix4898 = some suffix4899 := by decide +kernel

private theorem ok_root_10_11_8_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.l.l suffix4899 = some suffix4900 := by decide +kernel

private theorem ok_root_10_11_8_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.l.r suffix4900 = some suffix4930 := by decide +kernel

private theorem ok_root_10_11_8_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.l.l suffix4930 = some suffix4931 := by decide +kernel

private theorem ok_root_10_11_8_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.l.r suffix4931 = some suffix4942 := by decide +kernel

private theorem ok_root_10_11_8_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.l.l suffix4942 = some suffix4975 := by decide +kernel

private theorem ok_root_10_11_8_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.l.r suffix4975 = some suffix5008 := by decide +kernel

private theorem ok_root_10_11_8_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.l.l suffix5008 = some suffix5009 := by decide +kernel

private theorem ok_root_10_11_8_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.l.r suffix5009 = some suffix5042 := by decide +kernel

private theorem ok_root_10_11_8_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.l.l suffix5042 = some suffix5073 := by decide +kernel

private theorem ok_root_10_11_8_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.l.r suffix5073 = some suffix5106 := by decide +kernel

private theorem ok_root_10_11_8_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.l.l suffix5106 = some suffix5122 := by decide +kernel

private theorem ok_root_10_11_8_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.l.r suffix5122 = some suffix5152 := by decide +kernel

private theorem ok_root_10_11_8_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.l.l suffix5152 = some suffix5153 := by decide +kernel

private theorem ok_root_10_11_8_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.l.r suffix5153 = some suffix5154 := by decide +kernel

private theorem ok_root_10_11_8_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.l.l suffix5154 = some suffix5155 := by decide +kernel

private theorem ok_root_10_11_8_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.l.r suffix5155 = some suffix5156 := by decide +kernel

private theorem ok_root_10_11_8_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.l.l suffix5156 = some suffix5157 := by decide +kernel

private theorem ok_root_10_11_8_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.l.r suffix5157 = some suffix5183 := by decide +kernel

private theorem ok_root_10_11_8_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.l.l suffix5183 = some suffix5184 := by decide +kernel

private theorem ok_root_10_11_8_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.l.r suffix5184 = some suffix5202 := by decide +kernel

private theorem ok_root_10_11_8_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.l.l suffix5202 = some suffix5231 := by decide +kernel

private theorem ok_root_10_11_8_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.l.r suffix5231 = some suffix5264 := by decide +kernel

private theorem ok_root_10_11_8_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.l.l suffix5264 = some suffix5265 := by decide +kernel

private theorem ok_root_10_11_8_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.l.r suffix5265 = some suffix5298 := by decide +kernel

private theorem ok_root_10_11_8_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.l.l suffix5298 = some suffix5319 := by decide +kernel

private theorem ok_root_10_11_8_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.l.r suffix5319 = some suffix5352 := by decide +kernel

private theorem ok_root_10_11_8_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.l.l suffix5352 = some suffix5371 := by decide +kernel

private theorem ok_root_10_11_8_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.l.r suffix5371 = some suffix5404 := by decide +kernel

private theorem ok_root_10_11_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.l T4_11.l T5_8.l suffix4894 = some suffix5404 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.l T3_10.l T4_11.l T5_8.l suffix4895 = some suffix5404
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5152)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4942)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4899)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4896)
            · exact ok_root_10_11_8_b16_b0
            · exact ok_root_10_11_8_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4898)
            · exact ok_root_10_11_8_b16_b2
            · exact ok_root_10_11_8_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4900)
            · exact ok_root_10_11_8_b16_b4
            · exact ok_root_10_11_8_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4931)
            · exact ok_root_10_11_8_b16_b6
            · exact ok_root_10_11_8_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4975)
            · exact ok_root_10_11_8_b16_b8
            · exact ok_root_10_11_8_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5009)
            · exact ok_root_10_11_8_b16_b10
            · exact ok_root_10_11_8_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5073)
            · exact ok_root_10_11_8_b16_b12
            · exact ok_root_10_11_8_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5122)
            · exact ok_root_10_11_8_b16_b14
            · exact ok_root_10_11_8_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5202)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5153)
            · exact ok_root_10_11_8_b16_b16
            · exact ok_root_10_11_8_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5155)
            · exact ok_root_10_11_8_b16_b18
            · exact ok_root_10_11_8_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5157)
            · exact ok_root_10_11_8_b16_b20
            · exact ok_root_10_11_8_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5184)
            · exact ok_root_10_11_8_b16_b22
            · exact ok_root_10_11_8_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5298)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5231)
            · exact ok_root_10_11_8_b16_b24
            · exact ok_root_10_11_8_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
            · exact ok_root_10_11_8_b16_b26
            · exact ok_root_10_11_8_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5319)
            · exact ok_root_10_11_8_b16_b28
            · exact ok_root_10_11_8_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5371)
            · exact ok_root_10_11_8_b16_b30
            · exact ok_root_10_11_8_b16_b31

private theorem ok_root_10_11_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.l suffix5405 = some suffix5438 := by decide +kernel

private theorem ok_root_10_11_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.r suffix5438 = some suffix5439 := by decide +kernel

private theorem ok_root_10_11_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.l suffix5439 = some suffix5440 := by decide +kernel

private theorem ok_root_10_11_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.r suffix5440 = some suffix5441 := by decide +kernel

private theorem ok_root_10_11_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.l suffix5441 = some suffix5474 := by decide +kernel

private theorem ok_root_10_11_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.r suffix5474 = some suffix5503 := by decide +kernel

private theorem ok_root_10_11_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.l suffix5503 = some suffix5529 := by decide +kernel

private theorem ok_root_10_11_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.r suffix5529 = some suffix5552 := by decide +kernel

private theorem ok_root_10_11_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.l suffix5552 = some suffix5585 := by decide +kernel

private theorem ok_root_10_11_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.r suffix5585 = some suffix5613 := by decide +kernel

private theorem ok_root_10_11_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.l suffix5613 = some suffix5646 := by decide +kernel

private theorem ok_root_10_11_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.r suffix5646 = some suffix5670 := by decide +kernel

private theorem ok_root_10_11_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.l suffix5670 = some suffix5703 := by decide +kernel

private theorem ok_root_10_11_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.r suffix5703 = some suffix5736 := by decide +kernel

private theorem ok_root_10_11_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.l suffix5736 = some suffix5769 := by decide +kernel

private theorem ok_root_10_11_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.r suffix5769 = some suffix5802 := by decide +kernel

private theorem ok_root_10_11_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.l suffix5802 = some suffix5803 := by decide +kernel

private theorem ok_root_10_11_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.r suffix5803 = some suffix5804 := by decide +kernel

private theorem ok_root_10_11_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.l suffix5804 = some suffix5805 := by decide +kernel

private theorem ok_root_10_11_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.r suffix5805 = some suffix5806 := by decide +kernel

private theorem ok_root_10_11_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.l suffix5806 = some suffix5839 := by decide +kernel

private theorem ok_root_10_11_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.r suffix5839 = some suffix5869 := by decide +kernel

private theorem ok_root_10_11_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.l suffix5869 = some suffix5901 := by decide +kernel

private theorem ok_root_10_11_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.r suffix5901 = some suffix5934 := by decide +kernel

private theorem ok_root_10_11_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.l suffix5934 = some suffix5967 := by decide +kernel

private theorem ok_root_10_11_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.r suffix5967 = some suffix5999 := by decide +kernel

private theorem ok_root_10_11_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.l suffix5999 = some suffix6032 := by decide +kernel

private theorem ok_root_10_11_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.r suffix6032 = some suffix6065 := by decide +kernel

private theorem ok_root_10_11_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.l suffix6065 = some suffix6098 := by decide +kernel

private theorem ok_root_10_11_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.r suffix6098 = some suffix6131 := by decide +kernel

private theorem ok_root_10_11_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.l suffix6131 = some suffix6164 := by decide +kernel

private theorem ok_root_10_11_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.r suffix6164 = some suffix6197 := by decide +kernel

private theorem ok_root_10_11_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_6.r T2_5.l T3_10.l T4_11.l T5_8.r suffix5404 = some suffix6197 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.l T3_10.l T4_11.l T5_8.r suffix5405 = some suffix6197
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5802)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5552)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5441)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5438)
            · exact ok_root_10_11_8_b17_b0
            · exact ok_root_10_11_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5440)
            · exact ok_root_10_11_8_b17_b2
            · exact ok_root_10_11_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5474)
            · exact ok_root_10_11_8_b17_b4
            · exact ok_root_10_11_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5529)
            · exact ok_root_10_11_8_b17_b6
            · exact ok_root_10_11_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5585)
            · exact ok_root_10_11_8_b17_b8
            · exact ok_root_10_11_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
            · exact ok_root_10_11_8_b17_b10
            · exact ok_root_10_11_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5703)
            · exact ok_root_10_11_8_b17_b12
            · exact ok_root_10_11_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5769)
            · exact ok_root_10_11_8_b17_b14
            · exact ok_root_10_11_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5934)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5803)
            · exact ok_root_10_11_8_b17_b16
            · exact ok_root_10_11_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5805)
            · exact ok_root_10_11_8_b17_b18
            · exact ok_root_10_11_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5839)
            · exact ok_root_10_11_8_b17_b20
            · exact ok_root_10_11_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5901)
            · exact ok_root_10_11_8_b17_b22
            · exact ok_root_10_11_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5967)
            · exact ok_root_10_11_8_b17_b24
            · exact ok_root_10_11_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6032)
            · exact ok_root_10_11_8_b17_b26
            · exact ok_root_10_11_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6098)
            · exact ok_root_10_11_8_b17_b28
            · exact ok_root_10_11_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6164)
            · exact ok_root_10_11_8_b17_b30
            · exact ok_root_10_11_8_b17_b31

private theorem ok_root_10_11_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.l T4_11.r T5_8.l suffix6197 = some suffix6229 := by decide +kernel

private theorem ok_root_10_11_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_6.r T2_5.l T3_10.l T4_11.r T5_8.r suffix6229 = some suffix6363 := by decide +kernel

private theorem ok_root_10_11_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.r T4_11.l T5_8.l suffix6363 = some suffix6484 := by decide +kernel

private theorem ok_root_10_11_8_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.r.l T4_11.l.l T5_8.r.l suffix6485 = some suffix6486 := by decide +kernel

private theorem ok_root_10_11_8_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.r.l T4_11.l.l T5_8.r.r suffix6486 = some suffix6506 := by decide +kernel

private theorem ok_root_10_11_8_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.r.l T4_11.l.r T5_8.r.l suffix6506 = some suffix6507 := by decide +kernel

private theorem ok_root_10_11_8_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.r.l T4_11.l.r T5_8.r.r suffix6507 = some suffix6519 := by decide +kernel

private theorem ok_root_10_11_8_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.r.r T4_11.l.l T5_8.r.l suffix6519 = some suffix6520 := by decide +kernel

private theorem ok_root_10_11_8_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.r.r T4_11.l.l T5_8.r.r suffix6520 = some suffix6521 := by decide +kernel

private theorem ok_root_10_11_8_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.r.r T4_11.l.r T5_8.r.l suffix6521 = some suffix6521 := by decide +kernel

private theorem ok_root_10_11_8_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.r.r T4_11.l.r T5_8.r.r suffix6521 = some suffix6522 := by decide +kernel

private theorem ok_root_10_11_8_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.r.l T4_11.l.l T5_8.r.l suffix6522 = some suffix6555 := by decide +kernel

private theorem ok_root_10_11_8_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.r.l T4_11.l.l T5_8.r.r suffix6555 = some suffix6587 := by decide +kernel

private theorem ok_root_10_11_8_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.r.l T4_11.l.r T5_8.r.l suffix6587 = some suffix6617 := by decide +kernel

private theorem ok_root_10_11_8_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.r.l T4_11.l.r T5_8.r.r suffix6617 = some suffix6648 := by decide +kernel

private theorem ok_root_10_11_8_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.r.r T4_11.l.l T5_8.r.l suffix6648 = some suffix6649 := by decide +kernel

private theorem ok_root_10_11_8_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.r.r T4_11.l.l T5_8.r.r suffix6649 = some suffix6650 := by decide +kernel

private theorem ok_root_10_11_8_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.r.r T4_11.l.r T5_8.r.l suffix6650 = some suffix6651 := by decide +kernel

private theorem ok_root_10_11_8_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.r.r T4_11.l.r T5_8.r.r suffix6651 = some suffix6652 := by decide +kernel

private theorem ok_root_10_11_8_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.l T3_10.r.l T4_11.l.l T5_8.r.l suffix6652 = some suffix6674 := by decide +kernel

private theorem ok_root_10_11_8_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.l T3_10.r.l T4_11.l.l T5_8.r.r suffix6674 = some suffix6675 := by decide +kernel

private theorem ok_root_10_11_8_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.l T3_10.r.l T4_11.l.r T5_8.r.l suffix6675 = some suffix6676 := by decide +kernel

private theorem ok_root_10_11_8_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.l T3_10.r.l T4_11.l.r T5_8.r.r suffix6676 = some suffix6701 := by decide +kernel

private theorem ok_root_10_11_8_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.l T3_10.r.r T4_11.l.l T5_8.r.l suffix6701 = some suffix6702 := by decide +kernel

private theorem ok_root_10_11_8_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.l T3_10.r.r T4_11.l.l T5_8.r.r suffix6702 = some suffix6703 := by decide +kernel

private theorem ok_root_10_11_8_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.l T3_10.r.r T4_11.l.r T5_8.r.l suffix6703 = some suffix6704 := by decide +kernel

private theorem ok_root_10_11_8_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.l T3_10.r.r T4_11.l.r T5_8.r.r suffix6704 = some suffix6705 := by decide +kernel

private theorem ok_root_10_11_8_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.r T3_10.r.l T4_11.l.l T5_8.r.l suffix6705 = some suffix6738 := by decide +kernel

private theorem ok_root_10_11_8_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.r T3_10.r.l T4_11.l.l T5_8.r.r suffix6738 = some suffix6771 := by decide +kernel

private theorem ok_root_10_11_8_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.r T3_10.r.l T4_11.l.r T5_8.r.l suffix6771 = some suffix6804 := by decide +kernel

private theorem ok_root_10_11_8_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.r T3_10.r.l T4_11.l.r T5_8.r.r suffix6804 = some suffix6837 := by decide +kernel

private theorem ok_root_10_11_8_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.r T3_10.r.r T4_11.l.l T5_8.r.l suffix6837 = some suffix6838 := by decide +kernel

private theorem ok_root_10_11_8_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.r T3_10.r.r T4_11.l.l T5_8.r.r suffix6838 = some suffix6839 := by decide +kernel

private theorem ok_root_10_11_8_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.l.r T3_10.r.r T4_11.l.r T5_8.r.l suffix6839 = some suffix6840 := by decide +kernel

private theorem ok_root_10_11_8_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.l.r T3_10.r.r T4_11.l.r T5_8.r.r suffix6840 = some suffix6841 := by decide +kernel

private theorem ok_root_10_11_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_6.r T2_5.l T3_10.r T4_11.l T5_8.r suffix6484 = some suffix6841 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.l T3_10.r T4_11.l T5_8.r suffix6485 = some suffix6841
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6652)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6522)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6519)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6486)
            · exact ok_root_10_11_8_b21_b0
            · exact ok_root_10_11_8_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6507)
            · exact ok_root_10_11_8_b21_b2
            · exact ok_root_10_11_8_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6520)
            · exact ok_root_10_11_8_b21_b4
            · exact ok_root_10_11_8_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6521)
            · exact ok_root_10_11_8_b21_b6
            · exact ok_root_10_11_8_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6648)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6555)
            · exact ok_root_10_11_8_b21_b8
            · exact ok_root_10_11_8_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6617)
            · exact ok_root_10_11_8_b21_b10
            · exact ok_root_10_11_8_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6649)
            · exact ok_root_10_11_8_b21_b12
            · exact ok_root_10_11_8_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6651)
            · exact ok_root_10_11_8_b21_b14
            · exact ok_root_10_11_8_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6705)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6674)
            · exact ok_root_10_11_8_b21_b16
            · exact ok_root_10_11_8_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6676)
            · exact ok_root_10_11_8_b21_b18
            · exact ok_root_10_11_8_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6702)
            · exact ok_root_10_11_8_b21_b20
            · exact ok_root_10_11_8_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6704)
            · exact ok_root_10_11_8_b21_b22
            · exact ok_root_10_11_8_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6837)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6738)
            · exact ok_root_10_11_8_b21_b24
            · exact ok_root_10_11_8_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6804)
            · exact ok_root_10_11_8_b21_b26
            · exact ok_root_10_11_8_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6838)
            · exact ok_root_10_11_8_b21_b28
            · exact ok_root_10_11_8_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6840)
            · exact ok_root_10_11_8_b21_b30
            · exact ok_root_10_11_8_b21_b31

private theorem ok_root_10_11_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.r T4_11.r T5_8.l suffix6841 = some suffix6844 := by decide +kernel

private theorem ok_root_10_11_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_6.r T2_5.l T3_10.r T4_11.r T5_8.r suffix6844 = some suffix6919 := by decide +kernel

private theorem ok_root_10_11_8_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.l suffix6920 = some suffix6953 := by decide +kernel

private theorem ok_root_10_11_8_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.r suffix6953 = some suffix6986 := by decide +kernel

private theorem ok_root_10_11_8_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.l suffix6986 = some suffix7017 := by decide +kernel

private theorem ok_root_10_11_8_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.r suffix7017 = some suffix7050 := by decide +kernel

private theorem ok_root_10_11_8_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.l suffix7050 = some suffix7083 := by decide +kernel

private theorem ok_root_10_11_8_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.r suffix7083 = some suffix7116 := by decide +kernel

private theorem ok_root_10_11_8_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.l suffix7116 = some suffix7146 := by decide +kernel

private theorem ok_root_10_11_8_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.r suffix7146 = some suffix7179 := by decide +kernel

private theorem ok_root_10_11_8_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_11.l.l T5_8.l.l suffix7179 = some suffix7205 := by decide +kernel

private theorem ok_root_10_11_8_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_11.l.l T5_8.l.r suffix7205 = some suffix7238 := by decide +kernel

private theorem ok_root_10_11_8_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_11.l.r T5_8.l.l suffix7238 = some suffix7239 := by decide +kernel

private theorem ok_root_10_11_8_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_11.l.r T5_8.l.r suffix7239 = some suffix7272 := by decide +kernel

private theorem ok_root_10_11_8_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_11.l.l T5_8.l.l suffix7272 = some suffix7305 := by decide +kernel

private theorem ok_root_10_11_8_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_11.l.l T5_8.l.r suffix7305 = some suffix7338 := by decide +kernel

private theorem ok_root_10_11_8_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_11.l.r T5_8.l.l suffix7338 = some suffix7368 := by decide +kernel

private theorem ok_root_10_11_8_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_11.l.r T5_8.l.r suffix7368 = some suffix7401 := by decide +kernel

private theorem ok_root_10_11_8_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.l suffix7401 = some suffix7433 := by decide +kernel

private theorem ok_root_10_11_8_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.r suffix7433 = some suffix7466 := by decide +kernel

private theorem ok_root_10_11_8_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.l suffix7466 = some suffix7499 := by decide +kernel

private theorem ok_root_10_11_8_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.r suffix7499 = some suffix7532 := by decide +kernel

private theorem ok_root_10_11_8_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.l suffix7532 = some suffix7563 := by decide +kernel

private theorem ok_root_10_11_8_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.r suffix7563 = some suffix7596 := by decide +kernel

private theorem ok_root_10_11_8_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.l suffix7596 = some suffix7628 := by decide +kernel

private theorem ok_root_10_11_8_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.r suffix7628 = some suffix7661 := by decide +kernel

private theorem ok_root_10_11_8_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_11.l.l T5_8.l.l suffix7661 = some suffix7675 := by decide +kernel

private theorem ok_root_10_11_8_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_11.l.l T5_8.l.r suffix7675 = some suffix7707 := by decide +kernel

private theorem ok_root_10_11_8_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_11.l.r T5_8.l.l suffix7707 = some suffix7733 := by decide +kernel

private theorem ok_root_10_11_8_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_11.l.r T5_8.l.r suffix7733 = some suffix7766 := by decide +kernel

private theorem ok_root_10_11_8_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_11.l.l T5_8.l.l suffix7766 = some suffix7793 := by decide +kernel

private theorem ok_root_10_11_8_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_11.l.l T5_8.l.r suffix7793 = some suffix7826 := by decide +kernel

private theorem ok_root_10_11_8_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_11.l.r T5_8.l.l suffix7826 = some suffix7859 := by decide +kernel

private theorem ok_root_10_11_8_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_11.l.r T5_8.l.r suffix7859 = some suffix7892 := by decide +kernel

private theorem ok_root_10_11_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.r T2_5.r T3_10.l T4_11.l T5_8.l suffix6919 = some suffix7892 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.r T3_10.l T4_11.l T5_8.l suffix6920 = some suffix7892
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7401)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7179)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6953)
            · exact ok_root_10_11_8_b24_b0
            · exact ok_root_10_11_8_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7017)
            · exact ok_root_10_11_8_b24_b2
            · exact ok_root_10_11_8_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7083)
            · exact ok_root_10_11_8_b24_b4
            · exact ok_root_10_11_8_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7146)
            · exact ok_root_10_11_8_b24_b6
            · exact ok_root_10_11_8_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
            · exact ok_root_10_11_8_b24_b8
            · exact ok_root_10_11_8_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7239)
            · exact ok_root_10_11_8_b24_b10
            · exact ok_root_10_11_8_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7305)
            · exact ok_root_10_11_8_b24_b12
            · exact ok_root_10_11_8_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7368)
            · exact ok_root_10_11_8_b24_b14
            · exact ok_root_10_11_8_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7661)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7433)
            · exact ok_root_10_11_8_b24_b16
            · exact ok_root_10_11_8_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
            · exact ok_root_10_11_8_b24_b18
            · exact ok_root_10_11_8_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
            · exact ok_root_10_11_8_b24_b20
            · exact ok_root_10_11_8_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7628)
            · exact ok_root_10_11_8_b24_b22
            · exact ok_root_10_11_8_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7675)
            · exact ok_root_10_11_8_b24_b24
            · exact ok_root_10_11_8_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7733)
            · exact ok_root_10_11_8_b24_b26
            · exact ok_root_10_11_8_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7793)
            · exact ok_root_10_11_8_b24_b28
            · exact ok_root_10_11_8_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7859)
            · exact ok_root_10_11_8_b24_b30
            · exact ok_root_10_11_8_b24_b31

private theorem ok_root_10_11_8_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_11.l.l T5_8.r.l suffix7893 = some suffix7926 := by decide +kernel

private theorem ok_root_10_11_8_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_11.l.l T5_8.r.r suffix7926 = some suffix7946 := by decide +kernel

private theorem ok_root_10_11_8_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_11.l.r T5_8.r.l suffix7946 = some suffix7979 := by decide +kernel

private theorem ok_root_10_11_8_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_11.l.r T5_8.r.r suffix7979 = some suffix8003 := by decide +kernel

private theorem ok_root_10_11_8_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_11.l.l T5_8.r.l suffix8003 = some suffix8036 := by decide +kernel

private theorem ok_root_10_11_8_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_11.l.l T5_8.r.r suffix8036 = some suffix8069 := by decide +kernel

private theorem ok_root_10_11_8_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_11.l.r T5_8.r.l suffix8069 = some suffix8102 := by decide +kernel

private theorem ok_root_10_11_8_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_11.l.r T5_8.r.r suffix8102 = some suffix8135 := by decide +kernel

private theorem ok_root_10_11_8_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_11.l.l T5_8.r.l suffix8135 = some suffix8164 := by decide +kernel

private theorem ok_root_10_11_8_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_11.l.l T5_8.r.r suffix8164 = some suffix8174 := by decide +kernel

private theorem ok_root_10_11_8_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_11.l.r T5_8.r.l suffix8174 = some suffix8203 := by decide +kernel

private theorem ok_root_10_11_8_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_11.l.r T5_8.r.r suffix8203 = some suffix8204 := by decide +kernel

private theorem ok_root_10_11_8_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_11.l.l T5_8.r.l suffix8204 = some suffix8237 := by decide +kernel

private theorem ok_root_10_11_8_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_11.l.l T5_8.r.r suffix8237 = some suffix8261 := by decide +kernel

private theorem ok_root_10_11_8_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_11.l.r T5_8.r.l suffix8261 = some suffix8294 := by decide +kernel

private theorem ok_root_10_11_8_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_11.l.r T5_8.r.r suffix8294 = some suffix8322 := by decide +kernel

private theorem ok_root_10_11_8_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_11.l.l T5_8.r.l suffix8322 = some suffix8355 := by decide +kernel

private theorem ok_root_10_11_8_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_11.l.l T5_8.r.r suffix8355 = some suffix8388 := by decide +kernel

private theorem ok_root_10_11_8_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_11.l.r T5_8.r.l suffix8388 = some suffix8421 := by decide +kernel

private theorem ok_root_10_11_8_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_11.l.r T5_8.r.r suffix8421 = some suffix8454 := by decide +kernel

private theorem ok_root_10_11_8_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_11.l.l T5_8.r.l suffix8454 = some suffix8487 := by decide +kernel

private theorem ok_root_10_11_8_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_11.l.l T5_8.r.r suffix8487 = some suffix8520 := by decide +kernel

private theorem ok_root_10_11_8_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_11.l.r T5_8.r.l suffix8520 = some suffix8553 := by decide +kernel

private theorem ok_root_10_11_8_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_11.l.r T5_8.r.r suffix8553 = some suffix8586 := by decide +kernel

private theorem ok_root_10_11_8_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_11.l.l T5_8.r.l suffix8586 = some suffix8619 := by decide +kernel

private theorem ok_root_10_11_8_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_11.l.l T5_8.r.r suffix8619 = some suffix8642 := by decide +kernel

private theorem ok_root_10_11_8_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_11.l.r T5_8.r.l suffix8642 = some suffix8675 := by decide +kernel

private theorem ok_root_10_11_8_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_11.l.r T5_8.r.r suffix8675 = some suffix8706 := by decide +kernel

private theorem ok_root_10_11_8_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_11.l.l T5_8.r.l suffix8706 = some suffix8739 := by decide +kernel

private theorem ok_root_10_11_8_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_11.l.l T5_8.r.r suffix8739 = some suffix8772 := by decide +kernel

private theorem ok_root_10_11_8_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_11.l.r T5_8.r.l suffix8772 = some suffix8805 := by decide +kernel

private theorem ok_root_10_11_8_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_11.l.r T5_8.r.r suffix8805 = some suffix8838 := by decide +kernel

private theorem ok_root_10_11_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_6.r T2_5.r T3_10.l T4_11.l T5_8.r suffix7892 = some suffix8838 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.r T3_10.l T4_11.l T5_8.r suffix7893 = some suffix8838
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8322)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8135)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8003)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7926)
            · exact ok_root_10_11_8_b25_b0
            · exact ok_root_10_11_8_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7979)
            · exact ok_root_10_11_8_b25_b2
            · exact ok_root_10_11_8_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8036)
            · exact ok_root_10_11_8_b25_b4
            · exact ok_root_10_11_8_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8102)
            · exact ok_root_10_11_8_b25_b6
            · exact ok_root_10_11_8_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8164)
            · exact ok_root_10_11_8_b25_b8
            · exact ok_root_10_11_8_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8203)
            · exact ok_root_10_11_8_b25_b10
            · exact ok_root_10_11_8_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
            · exact ok_root_10_11_8_b25_b12
            · exact ok_root_10_11_8_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8294)
            · exact ok_root_10_11_8_b25_b14
            · exact ok_root_10_11_8_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8586)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8454)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8355)
            · exact ok_root_10_11_8_b25_b16
            · exact ok_root_10_11_8_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8421)
            · exact ok_root_10_11_8_b25_b18
            · exact ok_root_10_11_8_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8487)
            · exact ok_root_10_11_8_b25_b20
            · exact ok_root_10_11_8_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8553)
            · exact ok_root_10_11_8_b25_b22
            · exact ok_root_10_11_8_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8619)
            · exact ok_root_10_11_8_b25_b24
            · exact ok_root_10_11_8_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8675)
            · exact ok_root_10_11_8_b25_b26
            · exact ok_root_10_11_8_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8739)
            · exact ok_root_10_11_8_b25_b28
            · exact ok_root_10_11_8_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8805)
            · exact ok_root_10_11_8_b25_b30
            · exact ok_root_10_11_8_b25_b31

private theorem ok_root_10_11_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_6.r T2_5.r T3_10.l T4_11.r T5_8.l suffix8838 = some suffix9024 := by decide +kernel

private theorem ok_root_10_11_8_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_11.r.l T5_8.r.l suffix9025 = some suffix9026 := by decide +kernel

private theorem ok_root_10_11_8_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_11.r.l T5_8.r.r suffix9026 = some suffix9027 := by decide +kernel

private theorem ok_root_10_11_8_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_11.r.r T5_8.r.l suffix9027 = some suffix9027 := by decide +kernel

private theorem ok_root_10_11_8_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.l T3_10.l.l T4_11.r.r T5_8.r.r suffix9027 = some suffix9027 := by decide +kernel

private theorem ok_root_10_11_8_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_11.r.l T5_8.r.l suffix9027 = some suffix9028 := by decide +kernel

private theorem ok_root_10_11_8_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_11.r.l T5_8.r.r suffix9028 = some suffix9029 := by decide +kernel

private theorem ok_root_10_11_8_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_11.r.r T5_8.r.l suffix9029 = some suffix9030 := by decide +kernel

private theorem ok_root_10_11_8_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.l T3_10.l.r T4_11.r.r T5_8.r.r suffix9030 = some suffix9031 := by decide +kernel

private theorem ok_root_10_11_8_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_11.r.l T5_8.r.l suffix9031 = some suffix9032 := by decide +kernel

private theorem ok_root_10_11_8_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_11.r.l T5_8.r.r suffix9032 = some suffix9033 := by decide +kernel

private theorem ok_root_10_11_8_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_11.r.r T5_8.r.l suffix9033 = some suffix9033 := by decide +kernel

private theorem ok_root_10_11_8_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.r T3_10.l.l T4_11.r.r T5_8.r.r suffix9033 = some suffix9033 := by decide +kernel

private theorem ok_root_10_11_8_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_11.r.l T5_8.r.l suffix9033 = some suffix9034 := by decide +kernel

private theorem ok_root_10_11_8_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_11.r.l T5_8.r.r suffix9034 = some suffix9035 := by decide +kernel

private theorem ok_root_10_11_8_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_11.r.r T5_8.r.l suffix9035 = some suffix9036 := by decide +kernel

private theorem ok_root_10_11_8_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.r T3_10.l.r T4_11.r.r T5_8.r.r suffix9036 = some suffix9037 := by decide +kernel

private theorem ok_root_10_11_8_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_11.r.l T5_8.r.l suffix9037 = some suffix9070 := by decide +kernel

private theorem ok_root_10_11_8_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_11.r.l T5_8.r.r suffix9070 = some suffix9101 := by decide +kernel

private theorem ok_root_10_11_8_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_11.r.r T5_8.r.l suffix9101 = some suffix9102 := by decide +kernel

private theorem ok_root_10_11_8_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.l T3_10.l.l T4_11.r.r T5_8.r.r suffix9102 = some suffix9103 := by decide +kernel

private theorem ok_root_10_11_8_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_11.r.l T5_8.r.l suffix9103 = some suffix9136 := by decide +kernel

private theorem ok_root_10_11_8_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_11.r.l T5_8.r.r suffix9136 = some suffix9169 := by decide +kernel

private theorem ok_root_10_11_8_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_11.r.r T5_8.r.l suffix9169 = some suffix9170 := by decide +kernel

private theorem ok_root_10_11_8_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.l T3_10.l.r T4_11.r.r T5_8.r.r suffix9170 = some suffix9171 := by decide +kernel

private theorem ok_root_10_11_8_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_11.r.l T5_8.r.l suffix9171 = some suffix9204 := by decide +kernel

private theorem ok_root_10_11_8_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_11.r.l T5_8.r.r suffix9204 = some suffix9229 := by decide +kernel

private theorem ok_root_10_11_8_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_11.r.r T5_8.r.l suffix9229 = some suffix9230 := by decide +kernel

private theorem ok_root_10_11_8_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.r T3_10.l.l T4_11.r.r T5_8.r.r suffix9230 = some suffix9231 := by decide +kernel

private theorem ok_root_10_11_8_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_11.r.l T5_8.r.l suffix9231 = some suffix9264 := by decide +kernel

private theorem ok_root_10_11_8_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_11.r.l T5_8.r.r suffix9264 = some suffix9297 := by decide +kernel

private theorem ok_root_10_11_8_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_11.r.r T5_8.r.l suffix9297 = some suffix9298 := by decide +kernel

private theorem ok_root_10_11_8_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.r T3_10.l.r T4_11.r.r T5_8.r.r suffix9298 = some suffix9299 := by decide +kernel

private theorem ok_root_10_11_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_6.r T2_5.r T3_10.l T4_11.r T5_8.r suffix9024 = some suffix9299 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.r T3_10.l T4_11.r T5_8.r suffix9025 = some suffix9299
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9037)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9031)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9027)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9026)
            · exact ok_root_10_11_8_b27_b0
            · exact ok_root_10_11_8_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9027)
            · exact ok_root_10_11_8_b27_b2
            · exact ok_root_10_11_8_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9028)
            · exact ok_root_10_11_8_b27_b4
            · exact ok_root_10_11_8_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9030)
            · exact ok_root_10_11_8_b27_b6
            · exact ok_root_10_11_8_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9033)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9032)
            · exact ok_root_10_11_8_b27_b8
            · exact ok_root_10_11_8_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9033)
            · exact ok_root_10_11_8_b27_b10
            · exact ok_root_10_11_8_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9034)
            · exact ok_root_10_11_8_b27_b12
            · exact ok_root_10_11_8_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9036)
            · exact ok_root_10_11_8_b27_b14
            · exact ok_root_10_11_8_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9070)
            · exact ok_root_10_11_8_b27_b16
            · exact ok_root_10_11_8_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9102)
            · exact ok_root_10_11_8_b27_b18
            · exact ok_root_10_11_8_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9136)
            · exact ok_root_10_11_8_b27_b20
            · exact ok_root_10_11_8_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9170)
            · exact ok_root_10_11_8_b27_b22
            · exact ok_root_10_11_8_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9231)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9204)
            · exact ok_root_10_11_8_b27_b24
            · exact ok_root_10_11_8_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9230)
            · exact ok_root_10_11_8_b27_b26
            · exact ok_root_10_11_8_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9264)
            · exact ok_root_10_11_8_b27_b28
            · exact ok_root_10_11_8_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9298)
            · exact ok_root_10_11_8_b27_b30
            · exact ok_root_10_11_8_b27_b31

private theorem ok_root_10_11_8_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.l T3_10.r.l T4_11.l.l T5_8.l.l suffix9300 = some suffix9315 := by decide +kernel

private theorem ok_root_10_11_8_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.l T3_10.r.l T4_11.l.l T5_8.l.r suffix9315 = some suffix9348 := by decide +kernel

private theorem ok_root_10_11_8_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.l T3_10.r.l T4_11.l.r T5_8.l.l suffix9348 = some suffix9358 := by decide +kernel

private theorem ok_root_10_11_8_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.l T3_10.r.l T4_11.l.r T5_8.l.r suffix9358 = some suffix9389 := by decide +kernel

private theorem ok_root_10_11_8_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.l T3_10.r.r T4_11.l.l T5_8.l.l suffix9389 = some suffix9389 := by decide +kernel

private theorem ok_root_10_11_8_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.l T3_10.r.r T4_11.l.l T5_8.l.r suffix9389 = some suffix9390 := by decide +kernel

private theorem ok_root_10_11_8_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.l T3_10.r.r T4_11.l.r T5_8.l.l suffix9390 = some suffix9390 := by decide +kernel

private theorem ok_root_10_11_8_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.l T3_10.r.r T4_11.l.r T5_8.l.r suffix9390 = some suffix9391 := by decide +kernel

private theorem ok_root_10_11_8_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.r T3_10.r.l T4_11.l.l T5_8.l.l suffix9391 = some suffix9402 := by decide +kernel

private theorem ok_root_10_11_8_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.r T3_10.r.l T4_11.l.l T5_8.l.r suffix9402 = some suffix9434 := by decide +kernel

private theorem ok_root_10_11_8_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.r T3_10.r.l T4_11.l.r T5_8.l.l suffix9434 = some suffix9445 := by decide +kernel

private theorem ok_root_10_11_8_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.r T3_10.r.l T4_11.l.r T5_8.l.r suffix9445 = some suffix9476 := by decide +kernel

private theorem ok_root_10_11_8_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.r T3_10.r.r T4_11.l.l T5_8.l.l suffix9476 = some suffix9476 := by decide +kernel

private theorem ok_root_10_11_8_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.r T3_10.r.r T4_11.l.l T5_8.l.r suffix9476 = some suffix9477 := by decide +kernel

private theorem ok_root_10_11_8_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.r.r T3_10.r.r T4_11.l.r T5_8.l.l suffix9477 = some suffix9477 := by decide +kernel

private theorem ok_root_10_11_8_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.r.r T3_10.r.r T4_11.l.r T5_8.l.r suffix9477 = some suffix9478 := by decide +kernel

private theorem ok_root_10_11_8_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.l T3_10.r.l T4_11.l.l T5_8.l.l suffix9478 = some suffix9487 := by decide +kernel

private theorem ok_root_10_11_8_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.l T3_10.r.l T4_11.l.l T5_8.l.r suffix9487 = some suffix9518 := by decide +kernel

private theorem ok_root_10_11_8_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.l T3_10.r.l T4_11.l.r T5_8.l.l suffix9518 = some suffix9531 := by decide +kernel

private theorem ok_root_10_11_8_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.l T3_10.r.l T4_11.l.r T5_8.l.r suffix9531 = some suffix9564 := by decide +kernel

private theorem ok_root_10_11_8_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.l T3_10.r.r T4_11.l.l T5_8.l.l suffix9564 = some suffix9564 := by decide +kernel

private theorem ok_root_10_11_8_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.l T3_10.r.r T4_11.l.l T5_8.l.r suffix9564 = some suffix9565 := by decide +kernel

private theorem ok_root_10_11_8_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.l T3_10.r.r T4_11.l.r T5_8.l.l suffix9565 = some suffix9565 := by decide +kernel

private theorem ok_root_10_11_8_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.l T3_10.r.r T4_11.l.r T5_8.l.r suffix9565 = some suffix9566 := by decide +kernel

private theorem ok_root_10_11_8_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.r T3_10.r.l T4_11.l.l T5_8.l.l suffix9566 = some suffix9576 := by decide +kernel

private theorem ok_root_10_11_8_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.r T3_10.r.l T4_11.l.l T5_8.l.r suffix9576 = some suffix9608 := by decide +kernel

private theorem ok_root_10_11_8_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.r T3_10.r.l T4_11.l.r T5_8.l.l suffix9608 = some suffix9628 := by decide +kernel

private theorem ok_root_10_11_8_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.r T3_10.r.l T4_11.l.r T5_8.l.r suffix9628 = some suffix9661 := by decide +kernel

private theorem ok_root_10_11_8_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.r T3_10.r.r T4_11.l.l T5_8.l.l suffix9661 = some suffix9661 := by decide +kernel

private theorem ok_root_10_11_8_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.r T3_10.r.r T4_11.l.l T5_8.l.r suffix9661 = some suffix9662 := by decide +kernel

private theorem ok_root_10_11_8_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.r.r T3_10.r.r T4_11.l.r T5_8.l.l suffix9662 = some suffix9663 := by decide +kernel

private theorem ok_root_10_11_8_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.r.r T3_10.r.r T4_11.l.r T5_8.l.r suffix9663 = some suffix9664 := by decide +kernel

private theorem ok_root_10_11_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_6.r T2_5.r T3_10.r T4_11.l T5_8.l suffix9299 = some suffix9664 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.r T3_10.r T4_11.l T5_8.l suffix9300 = some suffix9664
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9478)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9391)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9315)
            · exact ok_root_10_11_8_b28_b0
            · exact ok_root_10_11_8_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9358)
            · exact ok_root_10_11_8_b28_b2
            · exact ok_root_10_11_8_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9389)
            · exact ok_root_10_11_8_b28_b4
            · exact ok_root_10_11_8_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9390)
            · exact ok_root_10_11_8_b28_b6
            · exact ok_root_10_11_8_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9476)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9402)
            · exact ok_root_10_11_8_b28_b8
            · exact ok_root_10_11_8_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9445)
            · exact ok_root_10_11_8_b28_b10
            · exact ok_root_10_11_8_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9476)
            · exact ok_root_10_11_8_b28_b12
            · exact ok_root_10_11_8_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9477)
            · exact ok_root_10_11_8_b28_b14
            · exact ok_root_10_11_8_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9566)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9564)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9487)
            · exact ok_root_10_11_8_b28_b16
            · exact ok_root_10_11_8_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
            · exact ok_root_10_11_8_b28_b18
            · exact ok_root_10_11_8_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9564)
            · exact ok_root_10_11_8_b28_b20
            · exact ok_root_10_11_8_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9565)
            · exact ok_root_10_11_8_b28_b22
            · exact ok_root_10_11_8_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9661)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9576)
            · exact ok_root_10_11_8_b28_b24
            · exact ok_root_10_11_8_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9628)
            · exact ok_root_10_11_8_b28_b26
            · exact ok_root_10_11_8_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9661)
            · exact ok_root_10_11_8_b28_b28
            · exact ok_root_10_11_8_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9663)
            · exact ok_root_10_11_8_b28_b30
            · exact ok_root_10_11_8_b28_b31

private theorem ok_root_10_11_8_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.l T3_10.r.l T4_11.l.l T5_8.r.l suffix9665 = some suffix9698 := by decide +kernel

private theorem ok_root_10_11_8_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.l T3_10.r.l T4_11.l.l T5_8.r.r suffix9698 = some suffix9730 := by decide +kernel

private theorem ok_root_10_11_8_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.l T3_10.r.l T4_11.l.r T5_8.r.l suffix9730 = some suffix9763 := by decide +kernel

private theorem ok_root_10_11_8_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.l T3_10.r.l T4_11.l.r T5_8.r.r suffix9763 = some suffix9796 := by decide +kernel

private theorem ok_root_10_11_8_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.l T3_10.r.r T4_11.l.l T5_8.r.l suffix9796 = some suffix9797 := by decide +kernel

private theorem ok_root_10_11_8_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.l T3_10.r.r T4_11.l.l T5_8.r.r suffix9797 = some suffix9798 := by decide +kernel

private theorem ok_root_10_11_8_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.l T3_10.r.r T4_11.l.r T5_8.r.l suffix9798 = some suffix9799 := by decide +kernel

private theorem ok_root_10_11_8_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.l T3_10.r.r T4_11.l.r T5_8.r.r suffix9799 = some suffix9800 := by decide +kernel

private theorem ok_root_10_11_8_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.r T3_10.r.l T4_11.l.l T5_8.r.l suffix9800 = some suffix9829 := by decide +kernel

private theorem ok_root_10_11_8_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.r T3_10.r.l T4_11.l.l T5_8.r.r suffix9829 = some suffix9845 := by decide +kernel

private theorem ok_root_10_11_8_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.r T3_10.r.l T4_11.l.r T5_8.r.l suffix9845 = some suffix9878 := by decide +kernel

private theorem ok_root_10_11_8_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.r T3_10.r.l T4_11.l.r T5_8.r.r suffix9878 = some suffix9906 := by decide +kernel

private theorem ok_root_10_11_8_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.r T3_10.r.r T4_11.l.l T5_8.r.l suffix9906 = some suffix9907 := by decide +kernel

private theorem ok_root_10_11_8_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.r T3_10.r.r T4_11.l.l T5_8.r.r suffix9907 = some suffix9908 := by decide +kernel

private theorem ok_root_10_11_8_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.r.r T3_10.r.r T4_11.l.r T5_8.r.l suffix9908 = some suffix9909 := by decide +kernel

private theorem ok_root_10_11_8_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.r.r T3_10.r.r T4_11.l.r T5_8.r.r suffix9909 = some suffix9910 := by decide +kernel

private theorem ok_root_10_11_8_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.l T3_10.r.l T4_11.l.l T5_8.r.l suffix9910 = some suffix9943 := by decide +kernel

private theorem ok_root_10_11_8_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.l T3_10.r.l T4_11.l.l T5_8.r.r suffix9943 = some suffix9976 := by decide +kernel

private theorem ok_root_10_11_8_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.l T3_10.r.l T4_11.l.r T5_8.r.l suffix9976 = some suffix10009 := by decide +kernel

private theorem ok_root_10_11_8_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.l T3_10.r.l T4_11.l.r T5_8.r.r suffix10009 = some suffix10042 := by decide +kernel

private theorem ok_root_10_11_8_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.l T3_10.r.r T4_11.l.l T5_8.r.l suffix10042 = some suffix10043 := by decide +kernel

private theorem ok_root_10_11_8_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.l T3_10.r.r T4_11.l.l T5_8.r.r suffix10043 = some suffix10044 := by decide +kernel

private theorem ok_root_10_11_8_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.l T3_10.r.r T4_11.l.r T5_8.r.l suffix10044 = some suffix10045 := by decide +kernel

private theorem ok_root_10_11_8_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.l T3_10.r.r T4_11.l.r T5_8.r.r suffix10045 = some suffix10046 := by decide +kernel

private theorem ok_root_10_11_8_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.r T3_10.r.l T4_11.l.l T5_8.r.l suffix10046 = some suffix10079 := by decide +kernel

private theorem ok_root_10_11_8_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.r T3_10.r.l T4_11.l.l T5_8.r.r suffix10079 = some suffix10109 := by decide +kernel

private theorem ok_root_10_11_8_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.r T3_10.r.l T4_11.l.r T5_8.r.l suffix10109 = some suffix10142 := by decide +kernel

private theorem ok_root_10_11_8_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.r T3_10.r.l T4_11.l.r T5_8.r.r suffix10142 = some suffix10175 := by decide +kernel

private theorem ok_root_10_11_8_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.r T3_10.r.r T4_11.l.l T5_8.r.l suffix10175 = some suffix10176 := by decide +kernel

private theorem ok_root_10_11_8_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.r T3_10.r.r T4_11.l.l T5_8.r.r suffix10176 = some suffix10177 := by decide +kernel

private theorem ok_root_10_11_8_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_5.r.r T3_10.r.r T4_11.l.r T5_8.r.l suffix10177 = some suffix10178 := by decide +kernel

private theorem ok_root_10_11_8_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_10.r.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_5.r.r T3_10.r.r T4_11.l.r T5_8.r.r suffix10178 = some suffix10179 := by decide +kernel

private theorem ok_root_10_11_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_6.r T2_5.r T3_10.r T4_11.l T5_8.r suffix9664 = some suffix10179 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.r T3_10.r T4_11.l T5_8.r suffix9665 = some suffix10179
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9910)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9800)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9698)
            · exact ok_root_10_11_8_b29_b0
            · exact ok_root_10_11_8_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9763)
            · exact ok_root_10_11_8_b29_b2
            · exact ok_root_10_11_8_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9797)
            · exact ok_root_10_11_8_b29_b4
            · exact ok_root_10_11_8_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9799)
            · exact ok_root_10_11_8_b29_b6
            · exact ok_root_10_11_8_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9906)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9829)
            · exact ok_root_10_11_8_b29_b8
            · exact ok_root_10_11_8_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9878)
            · exact ok_root_10_11_8_b29_b10
            · exact ok_root_10_11_8_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9907)
            · exact ok_root_10_11_8_b29_b12
            · exact ok_root_10_11_8_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9909)
            · exact ok_root_10_11_8_b29_b14
            · exact ok_root_10_11_8_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10046)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9943)
            · exact ok_root_10_11_8_b29_b16
            · exact ok_root_10_11_8_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10009)
            · exact ok_root_10_11_8_b29_b18
            · exact ok_root_10_11_8_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10043)
            · exact ok_root_10_11_8_b29_b20
            · exact ok_root_10_11_8_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10045)
            · exact ok_root_10_11_8_b29_b22
            · exact ok_root_10_11_8_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10175)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10079)
            · exact ok_root_10_11_8_b29_b24
            · exact ok_root_10_11_8_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10142)
            · exact ok_root_10_11_8_b29_b26
            · exact ok_root_10_11_8_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10176)
            · exact ok_root_10_11_8_b29_b28
            · exact ok_root_10_11_8_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10178)
            · exact ok_root_10_11_8_b29_b30
            · exact ok_root_10_11_8_b29_b31

private theorem ok_root_10_11_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_6.r T2_5.r T3_10.r T4_11.r T5_8.l suffix10179 = some suffix10258 := by decide +kernel

private theorem ok_root_10_11_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_6.r T2_5.r T3_10.r T4_11.r T5_8.r suffix10258 = some suffix10415 := by decide +kernel

private theorem ok_root_10_11_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_10.v).add T4_11.v).add T5_8.v) T1_6 T2_5 T3_10 T4_11 T5_8 suffix4453 = some suffix10415 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_5 T3_10 T4_11 T5_8 suffix4454 = some suffix10415
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4894)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4668)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4652)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4548)
            · exact ok_root_10_11_8_b0
            · exact ok_root_10_11_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4651)
            · exact ok_root_10_11_8_b2
            · exact ok_root_10_11_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4657)
            · exact ok_root_10_11_8_b4
            · exact ok_root_10_11_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4667)
            · exact ok_root_10_11_8_b6
            · exact ok_root_10_11_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4790)
            · exact ok_root_10_11_8_b8
            · exact ok_root_10_11_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4872)
            · exact ok_root_10_11_8_b10
            · exact ok_root_10_11_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4882)
            · exact ok_root_10_11_8_b12
            · exact ok_root_10_11_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4893)
            · exact ok_root_10_11_8_b14
            · exact ok_root_10_11_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6919)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6363)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
            · exact ok_root_10_11_8_b16
            · exact ok_root_10_11_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6229)
            · exact ok_root_10_11_8_b18
            · exact ok_root_10_11_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6484)
            · exact ok_root_10_11_8_b20
            · exact ok_root_10_11_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6844)
            · exact ok_root_10_11_8_b22
            · exact ok_root_10_11_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7892)
            · exact ok_root_10_11_8_b24
            · exact ok_root_10_11_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9024)
            · exact ok_root_10_11_8_b26
            · exact ok_root_10_11_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9664)
            · exact ok_root_10_11_8_b28
            · exact ok_root_10_11_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10258)
            · exact ok_root_10_11_8_b30
            · exact ok_root_10_11_8_b31

private theorem ok_root_10_11_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_6.l T2_5.l T3_10.l T4_11.l T5_9.l suffix10416 = some suffix10418 := by decide +kernel

private theorem ok_root_10_11_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_6.l T2_5.l T3_10.l T4_11.l T5_9.r suffix10418 = some suffix10418 := by decide +kernel

private theorem ok_root_10_11_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_6.l T2_5.l T3_10.l T4_11.r T5_9.l suffix10418 = some suffix10419 := by decide +kernel

private theorem ok_root_10_11_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_6.l T2_5.l T3_10.l T4_11.r T5_9.r suffix10419 = some suffix10419 := by decide +kernel

private theorem ok_root_10_11_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_6.l T2_5.l T3_10.r T4_11.l T5_9.l suffix10419 = some suffix10420 := by decide +kernel

private theorem ok_root_10_11_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_6.l T2_5.l T3_10.r T4_11.l T5_9.r suffix10420 = some suffix10420 := by decide +kernel

private theorem ok_root_10_11_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_6.l T2_5.l T3_10.r T4_11.r T5_9.l suffix10420 = some suffix10421 := by decide +kernel

private theorem ok_root_10_11_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_6.l T2_5.l T3_10.r T4_11.r T5_9.r suffix10421 = some suffix10421 := by decide +kernel

private theorem ok_root_10_11_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_6.l T2_5.r T3_10.l T4_11.l T5_9.l suffix10421 = some suffix10422 := by decide +kernel

private theorem ok_root_10_11_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_6.l T2_5.r T3_10.l T4_11.l T5_9.r suffix10422 = some suffix10422 := by decide +kernel

private theorem ok_root_10_11_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_6.l T2_5.r T3_10.l T4_11.r T5_9.l suffix10422 = some suffix10422 := by decide +kernel

private theorem ok_root_10_11_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_6.l T2_5.r T3_10.l T4_11.r T5_9.r suffix10422 = some suffix10422 := by decide +kernel

private theorem ok_root_10_11_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_6.l T2_5.r T3_10.r T4_11.l T5_9.l suffix10422 = some suffix10423 := by decide +kernel

private theorem ok_root_10_11_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_6.l T2_5.r T3_10.r T4_11.l T5_9.r suffix10423 = some suffix10423 := by decide +kernel

private theorem ok_root_10_11_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_6.l T2_5.r T3_10.r T4_11.r T5_9.l suffix10423 = some suffix10423 := by decide +kernel

private theorem ok_root_10_11_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_6.l T2_5.r T3_10.r T4_11.r T5_9.r suffix10423 = some suffix10423 := by decide +kernel

private theorem ok_root_10_11_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_6.r T2_5.l T3_10.l T4_11.l T5_9.l suffix10423 = some suffix10552 := by decide +kernel

private theorem ok_root_10_11_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_6.r T2_5.l T3_10.l T4_11.l T5_9.r suffix10552 = some suffix10553 := by decide +kernel

private theorem ok_root_10_11_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_6.r T2_5.l T3_10.l T4_11.r T5_9.l suffix10553 = some suffix10590 := by decide +kernel

private theorem ok_root_10_11_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_6.r T2_5.l T3_10.l T4_11.r T5_9.r suffix10590 = some suffix10591 := by decide +kernel

private theorem ok_root_10_11_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_6.r T2_5.l T3_10.r T4_11.l T5_9.l suffix10591 = some suffix10710 := by decide +kernel

private theorem ok_root_10_11_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_6.r T2_5.l T3_10.r T4_11.l T5_9.r suffix10710 = some suffix10711 := by decide +kernel

private theorem ok_root_10_11_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_6.r T2_5.l T3_10.r T4_11.r T5_9.l suffix10711 = some suffix10759 := by decide +kernel

private theorem ok_root_10_11_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_6.r T2_5.l T3_10.r T4_11.r T5_9.r suffix10759 = some suffix10760 := by decide +kernel

private theorem ok_root_10_11_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.l.v) T1_6.r T2_5.r T3_10.l T4_11.l T5_9.l suffix10760 = some suffix10943 := by decide +kernel

private theorem ok_root_10_11_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_9.r.v) T1_6.r T2_5.r T3_10.l T4_11.l T5_9.r suffix10943 = some suffix10944 := by decide +kernel

private theorem ok_root_10_11_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.l.v) T1_6.r T2_5.r T3_10.l T4_11.r T5_9.l suffix10944 = some suffix11023 := by decide +kernel

private theorem ok_root_10_11_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_9.r.v) T1_6.r T2_5.r T3_10.l T4_11.r T5_9.r suffix11023 = some suffix11024 := by decide +kernel

private theorem ok_root_10_11_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.l.v) T1_6.r T2_5.r T3_10.r T4_11.l T5_9.l suffix11024 = some suffix11197 := by decide +kernel

private theorem ok_root_10_11_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_6.r T2_5.r T3_10.r T4_11.l T5_9.r suffix11197 = some suffix11198 := by decide +kernel

private theorem ok_root_10_11_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_6.r T2_5.r T3_10.r T4_11.r T5_9.l suffix11198 = some suffix11295 := by decide +kernel

private theorem ok_root_10_11_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_6.r T2_5.r T3_10.r T4_11.r T5_9.r suffix11295 = some suffix11296 := by decide +kernel

private theorem ok_root_10_11_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_10.v).add T4_11.v).add T5_9.v) T1_6 T2_5 T3_10 T4_11 T5_9 suffix10415 = some suffix11296 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_5 T3_10 T4_11 T5_9 suffix10416 = some suffix11296
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10423)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10421)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10419)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10418)
            · exact ok_root_10_11_9_b0
            · exact ok_root_10_11_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10419)
            · exact ok_root_10_11_9_b2
            · exact ok_root_10_11_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10420)
            · exact ok_root_10_11_9_b4
            · exact ok_root_10_11_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10421)
            · exact ok_root_10_11_9_b6
            · exact ok_root_10_11_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
            · exact ok_root_10_11_9_b8
            · exact ok_root_10_11_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
            · exact ok_root_10_11_9_b10
            · exact ok_root_10_11_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10423)
            · exact ok_root_10_11_9_b12
            · exact ok_root_10_11_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10423)
            · exact ok_root_10_11_9_b14
            · exact ok_root_10_11_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10760)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10552)
            · exact ok_root_10_11_9_b16
            · exact ok_root_10_11_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10590)
            · exact ok_root_10_11_9_b18
            · exact ok_root_10_11_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10710)
            · exact ok_root_10_11_9_b20
            · exact ok_root_10_11_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10759)
            · exact ok_root_10_11_9_b22
            · exact ok_root_10_11_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11024)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10943)
            · exact ok_root_10_11_9_b24
            · exact ok_root_10_11_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11023)
            · exact ok_root_10_11_9_b26
            · exact ok_root_10_11_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11197)
            · exact ok_root_10_11_9_b28
            · exact ok_root_10_11_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11295)
            · exact ok_root_10_11_9_b30
            · exact ok_root_10_11_9_b31

private theorem ok_root_10_11_10 : run_root_10_11 T5_10 suffix11296 = some suffix11297 := by decide +kernel

private theorem ok_root_10_11_11 : run_root_10_11 T5_11 suffix11297 = some suffix11297 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix4399 = some suffix11297 := by
  have h12 : allH [] run_root_10_11 suffix11297 = some suffix11297 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix2214 = some suffix11297 := by
  have h12 : allH [] run_root_10 suffix11297 = some suffix11297 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix11297 = some suffix11328 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_5.v) T1_6 T2_5 L3 L4 L5 suffix0 = some suffix11328 := by
  have h12 : allH [] run_root suffix11328 = some suffix11328 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_5 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_05

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_6_5 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_5 L3 L4 L5 hs_6_5 = true := by
  rw [Replay06_05.original]
  exact Replay06_05.checked
#print axioms sub2_6_5
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_6_5 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
