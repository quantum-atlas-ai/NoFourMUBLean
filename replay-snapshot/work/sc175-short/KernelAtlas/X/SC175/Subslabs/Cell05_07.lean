import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell05_07
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_7.v).add v.v) T1_5 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix24 = some suffix188 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix188 = some suffix235 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix235 = some suffix264 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix264 = some suffix357 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix357 = some suffix376 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix376 = some suffix398 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix398 = some suffix453 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_7.v).add T3_8.v).add v.v) T1_5 T2_7 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix453 = some suffix453 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix453 = some suffix454 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix454 = some suffix455 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix455 = some suffix457 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix457 = some suffix460 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix460 = some suffix462 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix462 = some suffix490 := by decide +kernel

private noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_8.v).add T4_7.v).add v.v) T1_5 T2_7 T3_8 T4_7 v

private theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix490 = some suffix490 := by decide +kernel

private theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix490 = some suffix490 := by decide +kernel

private theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix490 = some suffix490 := by decide +kernel

private theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix490 = some suffix495 := by decide +kernel

private theorem ok_root_8_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.l T3_8.l T4_7.l T5_4.l suffix496 = some suffix503 := by decide +kernel

private theorem ok_root_8_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.l T3_8.l T4_7.l T5_4.r suffix503 = some suffix542 := by decide +kernel

private theorem ok_root_8_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.l T3_8.l T4_7.r T5_4.l suffix542 = some suffix546 := by decide +kernel

private theorem ok_root_8_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.l T3_8.l T4_7.r T5_4.r suffix546 = some suffix588 := by decide +kernel

private theorem ok_root_8_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.l T3_8.r T4_7.l T5_4.l suffix588 = some suffix591 := by decide +kernel

private theorem ok_root_8_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.l T3_8.r T4_7.l T5_4.r suffix591 = some suffix600 := by decide +kernel

private theorem ok_root_8_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.l T3_8.r T4_7.r T5_4.l suffix600 = some suffix601 := by decide +kernel

private theorem ok_root_8_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.l T3_8.r T4_7.r T5_4.r suffix601 = some suffix618 := by decide +kernel

private theorem ok_root_8_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.r T3_8.l T4_7.l T5_4.l suffix618 = some suffix725 := by decide +kernel

private theorem ok_root_8_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.r T3_8.l T4_7.l T5_4.r suffix725 = some suffix963 := by decide +kernel

private theorem ok_root_8_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.r T3_8.l T4_7.r T5_4.l suffix963 = some suffix970 := by decide +kernel

private theorem ok_root_8_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.r T3_8.l T4_7.r T5_4.r suffix970 = some suffix1218 := by decide +kernel

private theorem ok_root_8_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.r T3_8.r T4_7.l T5_4.l suffix1218 = some suffix1357 := by decide +kernel

private theorem ok_root_8_7_4_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.l suffix1358 = some suffix1359 := by decide +kernel

private theorem ok_root_8_7_4_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.r suffix1359 = some suffix1360 := by decide +kernel

private theorem ok_root_8_7_4_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.l suffix1360 = some suffix1393 := by decide +kernel

private theorem ok_root_8_7_4_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.r suffix1393 = some suffix1425 := by decide +kernel

private theorem ok_root_8_7_4_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.l suffix1425 = some suffix1426 := by decide +kernel

private theorem ok_root_8_7_4_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.r suffix1426 = some suffix1427 := by decide +kernel

private theorem ok_root_8_7_4_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.l suffix1427 = some suffix1428 := by decide +kernel

private theorem ok_root_8_7_4_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.r suffix1428 = some suffix1429 := by decide +kernel

private theorem ok_root_8_7_4_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.l suffix1429 = some suffix1450 := by decide +kernel

private theorem ok_root_8_7_4_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.r suffix1450 = some suffix1451 := by decide +kernel

private theorem ok_root_8_7_4_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.l suffix1451 = some suffix1484 := by decide +kernel

private theorem ok_root_8_7_4_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.r suffix1484 = some suffix1517 := by decide +kernel

private theorem ok_root_8_7_4_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.l suffix1517 = some suffix1518 := by decide +kernel

private theorem ok_root_8_7_4_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.r suffix1518 = some suffix1519 := by decide +kernel

private theorem ok_root_8_7_4_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.l suffix1519 = some suffix1552 := by decide +kernel

private theorem ok_root_8_7_4_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.r suffix1552 = some suffix1584 := by decide +kernel

private theorem ok_root_8_7_4_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.l suffix1584 = some suffix1585 := by decide +kernel

private theorem ok_root_8_7_4_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.r suffix1585 = some suffix1586 := by decide +kernel

private theorem ok_root_8_7_4_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.l suffix1586 = some suffix1596 := by decide +kernel

private theorem ok_root_8_7_4_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.r suffix1596 = some suffix1597 := by decide +kernel

private theorem ok_root_8_7_4_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.l suffix1597 = some suffix1597 := by decide +kernel

private theorem ok_root_8_7_4_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.r suffix1597 = some suffix1597 := by decide +kernel

private theorem ok_root_8_7_4_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.l suffix1597 = some suffix1598 := by decide +kernel

private theorem ok_root_8_7_4_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.r suffix1598 = some suffix1599 := by decide +kernel

private theorem ok_root_8_7_4_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.l suffix1599 = some suffix1600 := by decide +kernel

private theorem ok_root_8_7_4_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.r suffix1600 = some suffix1601 := by decide +kernel

private theorem ok_root_8_7_4_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.l suffix1601 = some suffix1628 := by decide +kernel

private theorem ok_root_8_7_4_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.r suffix1628 = some suffix1653 := by decide +kernel

private theorem ok_root_8_7_4_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.l suffix1653 = some suffix1654 := by decide +kernel

private theorem ok_root_8_7_4_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.r suffix1654 = some suffix1654 := by decide +kernel

private theorem ok_root_8_7_4_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.l suffix1654 = some suffix1674 := by decide +kernel

private theorem ok_root_8_7_4_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.r suffix1674 = some suffix1690 := by decide +kernel

private theorem ok_root_8_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.r T3_8.r T4_7.l T5_4.r suffix1357 = some suffix1690 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_7.r T3_8.r T4_7.l T5_4.r suffix1358 = some suffix1690
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1584)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
            · exact ok_root_8_7_4_b13_b0
            · exact ok_root_8_7_4_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_8_7_4_b13_b2
            · exact ok_root_8_7_4_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
            · exact ok_root_8_7_4_b13_b4
            · exact ok_root_8_7_4_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
            · exact ok_root_8_7_4_b13_b6
            · exact ok_root_8_7_4_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1517)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
            · exact ok_root_8_7_4_b13_b8
            · exact ok_root_8_7_4_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1484)
            · exact ok_root_8_7_4_b13_b10
            · exact ok_root_8_7_4_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
            · exact ok_root_8_7_4_b13_b12
            · exact ok_root_8_7_4_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1552)
            · exact ok_root_8_7_4_b13_b14
            · exact ok_root_8_7_4_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1585)
            · exact ok_root_8_7_4_b13_b16
            · exact ok_root_8_7_4_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1596)
            · exact ok_root_8_7_4_b13_b18
            · exact ok_root_8_7_4_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
            · exact ok_root_8_7_4_b13_b20
            · exact ok_root_8_7_4_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
            · exact ok_root_8_7_4_b13_b22
            · exact ok_root_8_7_4_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
            · exact ok_root_8_7_4_b13_b24
            · exact ok_root_8_7_4_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
            · exact ok_root_8_7_4_b13_b26
            · exact ok_root_8_7_4_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1654)
            · exact ok_root_8_7_4_b13_b28
            · exact ok_root_8_7_4_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1674)
            · exact ok_root_8_7_4_b13_b30
            · exact ok_root_8_7_4_b13_b31

private theorem ok_root_8_7_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.r T3_8.r T4_7.r T5_4.l suffix1690 = some suffix1773 := by decide +kernel

private theorem ok_root_8_7_4_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.r.l T5_4.r.l suffix1774 = some suffix1807 := by decide +kernel

private theorem ok_root_8_7_4_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.r.l T5_4.r.r suffix1807 = some suffix1840 := by decide +kernel

private theorem ok_root_8_7_4_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.r.r T5_4.r.l suffix1840 = some suffix1872 := by decide +kernel

private theorem ok_root_8_7_4_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.r.r T5_4.r.r suffix1872 = some suffix1905 := by decide +kernel

private theorem ok_root_8_7_4_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.r.l T5_4.r.l suffix1905 = some suffix1937 := by decide +kernel

private theorem ok_root_8_7_4_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.r.l T5_4.r.r suffix1937 = some suffix1970 := by decide +kernel

private theorem ok_root_8_7_4_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.r.r T5_4.r.l suffix1970 = some suffix2002 := by decide +kernel

private theorem ok_root_8_7_4_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.r.r T5_4.r.r suffix2002 = some suffix2035 := by decide +kernel

private theorem ok_root_8_7_4_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.r.l T5_4.r.l suffix2035 = some suffix2068 := by decide +kernel

private theorem ok_root_8_7_4_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.r.l T5_4.r.r suffix2068 = some suffix2101 := by decide +kernel

private theorem ok_root_8_7_4_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.r.r T5_4.r.l suffix2101 = some suffix2132 := by decide +kernel

private theorem ok_root_8_7_4_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.r.r T5_4.r.r suffix2132 = some suffix2165 := by decide +kernel

private theorem ok_root_8_7_4_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.r.l T5_4.r.l suffix2165 = some suffix2198 := by decide +kernel

private theorem ok_root_8_7_4_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.r.l T5_4.r.r suffix2198 = some suffix2231 := by decide +kernel

private theorem ok_root_8_7_4_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.r.r T5_4.r.l suffix2231 = some suffix2264 := by decide +kernel

private theorem ok_root_8_7_4_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.r.r T5_4.r.r suffix2264 = some suffix2297 := by decide +kernel

private theorem ok_root_8_7_4_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.r.l T5_4.r.l suffix2297 = some suffix2316 := by decide +kernel

private theorem ok_root_8_7_4_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.r.l T5_4.r.r suffix2316 = some suffix2341 := by decide +kernel

private theorem ok_root_8_7_4_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.r.r T5_4.r.l suffix2341 = some suffix2342 := by decide +kernel

private theorem ok_root_8_7_4_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.r.r T5_4.r.r suffix2342 = some suffix2343 := by decide +kernel

private theorem ok_root_8_7_4_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.r.l T5_4.r.l suffix2343 = some suffix2344 := by decide +kernel

private theorem ok_root_8_7_4_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.r.l T5_4.r.r suffix2344 = some suffix2345 := by decide +kernel

private theorem ok_root_8_7_4_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.r.r T5_4.r.l suffix2345 = some suffix2346 := by decide +kernel

private theorem ok_root_8_7_4_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.r.r T5_4.r.r suffix2346 = some suffix2347 := by decide +kernel

private theorem ok_root_8_7_4_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.r.l T5_4.r.l suffix2347 = some suffix2378 := by decide +kernel

private theorem ok_root_8_7_4_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.r.l T5_4.r.r suffix2378 = some suffix2411 := by decide +kernel

private theorem ok_root_8_7_4_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.r.r T5_4.r.l suffix2411 = some suffix2428 := by decide +kernel

private theorem ok_root_8_7_4_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.r.r T5_4.r.r suffix2428 = some suffix2461 := by decide +kernel

private theorem ok_root_8_7_4_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.r.l T5_4.r.l suffix2461 = some suffix2493 := by decide +kernel

private theorem ok_root_8_7_4_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.r.l T5_4.r.r suffix2493 = some suffix2526 := by decide +kernel

private theorem ok_root_8_7_4_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.r.r T5_4.r.l suffix2526 = some suffix2557 := by decide +kernel

private theorem ok_root_8_7_4_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.r.r T5_4.r.r suffix2557 = some suffix2590 := by decide +kernel

private theorem ok_root_8_7_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.r T3_8.r T4_7.r T5_4.r suffix1773 = some suffix2590 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_7.r T3_8.r T4_7.r T5_4.r suffix1774 = some suffix2590
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2035)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1807)
            · exact ok_root_8_7_4_b15_b0
            · exact ok_root_8_7_4_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1872)
            · exact ok_root_8_7_4_b15_b2
            · exact ok_root_8_7_4_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1937)
            · exact ok_root_8_7_4_b15_b4
            · exact ok_root_8_7_4_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2002)
            · exact ok_root_8_7_4_b15_b6
            · exact ok_root_8_7_4_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2068)
            · exact ok_root_8_7_4_b15_b8
            · exact ok_root_8_7_4_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2132)
            · exact ok_root_8_7_4_b15_b10
            · exact ok_root_8_7_4_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
            · exact ok_root_8_7_4_b15_b12
            · exact ok_root_8_7_4_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
            · exact ok_root_8_7_4_b15_b14
            · exact ok_root_8_7_4_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2316)
            · exact ok_root_8_7_4_b15_b16
            · exact ok_root_8_7_4_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2342)
            · exact ok_root_8_7_4_b15_b18
            · exact ok_root_8_7_4_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2344)
            · exact ok_root_8_7_4_b15_b20
            · exact ok_root_8_7_4_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
            · exact ok_root_8_7_4_b15_b22
            · exact ok_root_8_7_4_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2378)
            · exact ok_root_8_7_4_b15_b24
            · exact ok_root_8_7_4_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2428)
            · exact ok_root_8_7_4_b15_b26
            · exact ok_root_8_7_4_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
            · exact ok_root_8_7_4_b15_b28
            · exact ok_root_8_7_4_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2557)
            · exact ok_root_8_7_4_b15_b30
            · exact ok_root_8_7_4_b15_b31

private theorem ok_root_8_7_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_7.l T3_8.l T4_7.l T5_4.l suffix2590 = some suffix2590 := by decide +kernel

private theorem ok_root_8_7_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_7.l T3_8.l T4_7.l T5_4.r suffix2590 = some suffix2591 := by decide +kernel

private theorem ok_root_8_7_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_7.l T3_8.l T4_7.r T5_4.l suffix2591 = some suffix2591 := by decide +kernel

private theorem ok_root_8_7_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_7.l T3_8.l T4_7.r T5_4.r suffix2591 = some suffix2592 := by decide +kernel

private theorem ok_root_8_7_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_7.l T3_8.r T4_7.l T5_4.l suffix2592 = some suffix2592 := by decide +kernel

private theorem ok_root_8_7_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_7.l T3_8.r T4_7.l T5_4.r suffix2592 = some suffix2592 := by decide +kernel

private theorem ok_root_8_7_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_7.l T3_8.r T4_7.r T5_4.l suffix2592 = some suffix2592 := by decide +kernel

private theorem ok_root_8_7_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_7.l T3_8.r T4_7.r T5_4.r suffix2592 = some suffix2593 := by decide +kernel

private theorem ok_root_8_7_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_7.r T3_8.l T4_7.l T5_4.l suffix2593 = some suffix2594 := by decide +kernel

private theorem ok_root_8_7_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_7.r T3_8.l T4_7.l T5_4.r suffix2594 = some suffix2597 := by decide +kernel

private theorem ok_root_8_7_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_7.r T3_8.l T4_7.r T5_4.l suffix2597 = some suffix2597 := by decide +kernel

private theorem ok_root_8_7_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_7.r T3_8.l T4_7.r T5_4.r suffix2597 = some suffix2602 := by decide +kernel

private theorem ok_root_8_7_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_7.r T3_8.r T4_7.l T5_4.l suffix2602 = some suffix2604 := by decide +kernel

private theorem ok_root_8_7_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_7.r T3_8.r T4_7.l T5_4.r suffix2604 = some suffix2609 := by decide +kernel

private theorem ok_root_8_7_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_7.r T3_8.r T4_7.r T5_4.l suffix2609 = some suffix2612 := by decide +kernel

private theorem ok_root_8_7_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_7.r T3_8.r T4_7.r T5_4.r suffix2612 = some suffix2625 := by decide +kernel

private theorem ok_root_8_7_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_8.v).add T4_7.v).add T5_4.v) T1_5 T2_7 T3_8 T4_7 T5_4 suffix495 = some suffix2625 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_7 T3_8 T4_7 T5_4 suffix496 = some suffix2625
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix618)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
            · exact ok_root_8_7_4_b0
            · exact ok_root_8_7_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix546)
            · exact ok_root_8_7_4_b2
            · exact ok_root_8_7_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_8_7_4_b4
            · exact ok_root_8_7_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
            · exact ok_root_8_7_4_b6
            · exact ok_root_8_7_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix725)
            · exact ok_root_8_7_4_b8
            · exact ok_root_8_7_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix970)
            · exact ok_root_8_7_4_b10
            · exact ok_root_8_7_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
            · exact ok_root_8_7_4_b12
            · exact ok_root_8_7_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1773)
            · exact ok_root_8_7_4_b14
            · exact ok_root_8_7_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2593)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
            · exact ok_root_8_7_4_b16
            · exact ok_root_8_7_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_8_7_4_b18
            · exact ok_root_8_7_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
            · exact ok_root_8_7_4_b20
            · exact ok_root_8_7_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
            · exact ok_root_8_7_4_b22
            · exact ok_root_8_7_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2594)
            · exact ok_root_8_7_4_b24
            · exact ok_root_8_7_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2597)
            · exact ok_root_8_7_4_b26
            · exact ok_root_8_7_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2604)
            · exact ok_root_8_7_4_b28
            · exact ok_root_8_7_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
            · exact ok_root_8_7_4_b30
            · exact ok_root_8_7_4_b31

private theorem ok_root_8_7_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_7.l T3_8.l T4_7.l T5_5.l suffix2626 = some suffix2629 := by decide +kernel

private theorem ok_root_8_7_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_7.l T3_8.l T4_7.l T5_5.r suffix2629 = some suffix2629 := by decide +kernel

private theorem ok_root_8_7_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_7.l T3_8.l T4_7.r T5_5.l suffix2629 = some suffix2641 := by decide +kernel

private theorem ok_root_8_7_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_7.l T3_8.l T4_7.r T5_5.r suffix2641 = some suffix2642 := by decide +kernel

private theorem ok_root_8_7_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_7.l T3_8.r T4_7.l T5_5.l suffix2642 = some suffix2643 := by decide +kernel

private theorem ok_root_8_7_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_7.l T3_8.r T4_7.l T5_5.r suffix2643 = some suffix2643 := by decide +kernel

private theorem ok_root_8_7_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_7.l T3_8.r T4_7.r T5_5.l suffix2643 = some suffix2656 := by decide +kernel

private theorem ok_root_8_7_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_7.l T3_8.r T4_7.r T5_5.r suffix2656 = some suffix2657 := by decide +kernel

private theorem ok_root_8_7_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_7.r T3_8.l T4_7.l T5_5.l suffix2657 = some suffix2669 := by decide +kernel

private theorem ok_root_8_7_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_7.r T3_8.l T4_7.l T5_5.r suffix2669 = some suffix2670 := by decide +kernel

private theorem ok_root_8_7_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_7.r T3_8.l T4_7.r T5_5.l suffix2670 = some suffix2773 := by decide +kernel

private theorem ok_root_8_7_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_7.r T3_8.l T4_7.r T5_5.r suffix2773 = some suffix2774 := by decide +kernel

private theorem ok_root_8_7_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_7.r T3_8.r T4_7.l T5_5.l suffix2774 = some suffix2787 := by decide +kernel

private theorem ok_root_8_7_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_7.r T3_8.r T4_7.l T5_5.r suffix2787 = some suffix2788 := by decide +kernel

private theorem ok_root_8_7_5_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.l suffix2789 = some suffix2822 := by decide +kernel

private theorem ok_root_8_7_5_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.r suffix2822 = some suffix2823 := by decide +kernel

private theorem ok_root_8_7_5_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.l suffix2823 = some suffix2856 := by decide +kernel

private theorem ok_root_8_7_5_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.r suffix2856 = some suffix2857 := by decide +kernel

private theorem ok_root_8_7_5_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.l suffix2857 = some suffix2884 := by decide +kernel

private theorem ok_root_8_7_5_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.r suffix2884 = some suffix2885 := by decide +kernel

private theorem ok_root_8_7_5_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.l suffix2885 = some suffix2918 := by decide +kernel

private theorem ok_root_8_7_5_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.r suffix2918 = some suffix2919 := by decide +kernel

private theorem ok_root_8_7_5_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.l suffix2919 = some suffix2952 := by decide +kernel

private theorem ok_root_8_7_5_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.r suffix2952 = some suffix2953 := by decide +kernel

private theorem ok_root_8_7_5_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.l suffix2953 = some suffix2986 := by decide +kernel

private theorem ok_root_8_7_5_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.r suffix2986 = some suffix3016 := by decide +kernel

private theorem ok_root_8_7_5_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.l suffix3016 = some suffix3049 := by decide +kernel

private theorem ok_root_8_7_5_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.r suffix3049 = some suffix3050 := by decide +kernel

private theorem ok_root_8_7_5_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.l suffix3050 = some suffix3083 := by decide +kernel

private theorem ok_root_8_7_5_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.r suffix3083 = some suffix3116 := by decide +kernel

private theorem ok_root_8_7_5_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.l suffix3116 = some suffix3117 := by decide +kernel

private theorem ok_root_8_7_5_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.r suffix3117 = some suffix3118 := by decide +kernel

private theorem ok_root_8_7_5_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.l suffix3118 = some suffix3119 := by decide +kernel

private theorem ok_root_8_7_5_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.r suffix3119 = some suffix3120 := by decide +kernel

private theorem ok_root_8_7_5_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.l suffix3120 = some suffix3121 := by decide +kernel

private theorem ok_root_8_7_5_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.r suffix3121 = some suffix3122 := by decide +kernel

private theorem ok_root_8_7_5_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.l suffix3122 = some suffix3123 := by decide +kernel

private theorem ok_root_8_7_5_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.r suffix3123 = some suffix3124 := by decide +kernel

private theorem ok_root_8_7_5_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.l suffix3124 = some suffix3125 := by decide +kernel

private theorem ok_root_8_7_5_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.r suffix3125 = some suffix3126 := by decide +kernel

private theorem ok_root_8_7_5_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.l suffix3126 = some suffix3156 := by decide +kernel

private theorem ok_root_8_7_5_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.r suffix3156 = some suffix3157 := by decide +kernel

private theorem ok_root_8_7_5_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.l suffix3157 = some suffix3158 := by decide +kernel

private theorem ok_root_8_7_5_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.r suffix3158 = some suffix3159 := by decide +kernel

private theorem ok_root_8_7_5_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.l suffix3159 = some suffix3192 := by decide +kernel

private theorem ok_root_8_7_5_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.r suffix3192 = some suffix3193 := by decide +kernel

private theorem ok_root_8_7_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_7.r T3_8.r T4_7.r T5_5.l suffix2788 = some suffix3193 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_7.r T3_8.r T4_7.r T5_5.l suffix2789 = some suffix3193
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3116)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2857)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2822)
            · exact ok_root_8_7_5_b14_b0
            · exact ok_root_8_7_5_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
            · exact ok_root_8_7_5_b14_b2
            · exact ok_root_8_7_5_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2884)
            · exact ok_root_8_7_5_b14_b4
            · exact ok_root_8_7_5_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
            · exact ok_root_8_7_5_b14_b6
            · exact ok_root_8_7_5_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2952)
            · exact ok_root_8_7_5_b14_b8
            · exact ok_root_8_7_5_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2986)
            · exact ok_root_8_7_5_b14_b10
            · exact ok_root_8_7_5_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3049)
            · exact ok_root_8_7_5_b14_b12
            · exact ok_root_8_7_5_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3083)
            · exact ok_root_8_7_5_b14_b14
            · exact ok_root_8_7_5_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
            · exact ok_root_8_7_5_b14_b16
            · exact ok_root_8_7_5_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3119)
            · exact ok_root_8_7_5_b14_b18
            · exact ok_root_8_7_5_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3121)
            · exact ok_root_8_7_5_b14_b20
            · exact ok_root_8_7_5_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3123)
            · exact ok_root_8_7_5_b14_b22
            · exact ok_root_8_7_5_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3125)
            · exact ok_root_8_7_5_b14_b24
            · exact ok_root_8_7_5_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3156)
            · exact ok_root_8_7_5_b14_b26
            · exact ok_root_8_7_5_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
            · exact ok_root_8_7_5_b14_b28
            · exact ok_root_8_7_5_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3192)
            · exact ok_root_8_7_5_b14_b30
            · exact ok_root_8_7_5_b14_b31

private theorem ok_root_8_7_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_7.r T3_8.r T4_7.r T5_5.r suffix3193 = some suffix3202 := by decide +kernel

private theorem ok_root_8_7_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_7.l T3_8.l T4_7.l T5_5.l suffix3202 = some suffix3202 := by decide +kernel

private theorem ok_root_8_7_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_7.l T3_8.l T4_7.l T5_5.r suffix3202 = some suffix3202 := by decide +kernel

private theorem ok_root_8_7_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_7.l T3_8.l T4_7.r T5_5.l suffix3202 = some suffix3203 := by decide +kernel

private theorem ok_root_8_7_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_7.l T3_8.l T4_7.r T5_5.r suffix3203 = some suffix3203 := by decide +kernel

private theorem ok_root_8_7_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_7.l T3_8.r T4_7.l T5_5.l suffix3203 = some suffix3203 := by decide +kernel

private theorem ok_root_8_7_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_7.l T3_8.r T4_7.l T5_5.r suffix3203 = some suffix3203 := by decide +kernel

private theorem ok_root_8_7_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_7.l T3_8.r T4_7.r T5_5.l suffix3203 = some suffix3204 := by decide +kernel

private theorem ok_root_8_7_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_7.l T3_8.r T4_7.r T5_5.r suffix3204 = some suffix3204 := by decide +kernel

private theorem ok_root_8_7_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_7.r T3_8.l T4_7.l T5_5.l suffix3204 = some suffix3205 := by decide +kernel

private theorem ok_root_8_7_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_7.r T3_8.l T4_7.l T5_5.r suffix3205 = some suffix3205 := by decide +kernel

private theorem ok_root_8_7_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_7.r T3_8.l T4_7.r T5_5.l suffix3205 = some suffix3206 := by decide +kernel

private theorem ok_root_8_7_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_7.r T3_8.l T4_7.r T5_5.r suffix3206 = some suffix3206 := by decide +kernel

private theorem ok_root_8_7_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_7.r T3_8.r T4_7.l T5_5.l suffix3206 = some suffix3207 := by decide +kernel

private theorem ok_root_8_7_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_7.r T3_8.r T4_7.l T5_5.r suffix3207 = some suffix3207 := by decide +kernel

private theorem ok_root_8_7_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_7.r T3_8.r T4_7.r T5_5.l suffix3207 = some suffix3216 := by decide +kernel

private theorem ok_root_8_7_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_7.r T3_8.r T4_7.r T5_5.r suffix3216 = some suffix3217 := by decide +kernel

private theorem ok_root_8_7_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_8.v).add T4_7.v).add T5_5.v) T1_5 T2_7 T3_8 T4_7 T5_5 suffix2625 = some suffix3217 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_7 T3_8 T4_7 T5_5 suffix2626 = some suffix3217
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3202)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2657)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2629)
            · exact ok_root_8_7_5_b0
            · exact ok_root_8_7_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2641)
            · exact ok_root_8_7_5_b2
            · exact ok_root_8_7_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2643)
            · exact ok_root_8_7_5_b4
            · exact ok_root_8_7_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2656)
            · exact ok_root_8_7_5_b6
            · exact ok_root_8_7_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2774)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2669)
            · exact ok_root_8_7_5_b8
            · exact ok_root_8_7_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2773)
            · exact ok_root_8_7_5_b10
            · exact ok_root_8_7_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2787)
            · exact ok_root_8_7_5_b12
            · exact ok_root_8_7_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
            · exact ok_root_8_7_5_b14
            · exact ok_root_8_7_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3204)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3203)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3202)
            · exact ok_root_8_7_5_b16
            · exact ok_root_8_7_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3203)
            · exact ok_root_8_7_5_b18
            · exact ok_root_8_7_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3203)
            · exact ok_root_8_7_5_b20
            · exact ok_root_8_7_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3204)
            · exact ok_root_8_7_5_b22
            · exact ok_root_8_7_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
            · exact ok_root_8_7_5_b24
            · exact ok_root_8_7_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3206)
            · exact ok_root_8_7_5_b26
            · exact ok_root_8_7_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3207)
            · exact ok_root_8_7_5_b28
            · exact ok_root_8_7_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
            · exact ok_root_8_7_5_b30
            · exact ok_root_8_7_5_b31

private theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix3217 = some suffix3218 := by decide +kernel

private theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix3218 = some suffix3218 := by decide +kernel

private theorem ok_root_8_7_8 : run_root_8_7 T5_8 suffix3218 = some suffix3218 := by decide +kernel

private theorem ok_root_8_7_9 : run_root_8_7 T5_9 suffix3218 = some suffix3218 := by decide +kernel

private theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix3218 = some suffix3218 := by decide +kernel

private theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix3218 = some suffix3218 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix490 = some suffix3218 := by
  have h12 : allH [] run_root_8_7 suffix3218 = some suffix3218 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_8.v).add T4_8.v).add v.v) T1_5 T2_7 T3_8 T4_8 v

private theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix3218 = some suffix3218 := by decide +kernel

private theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix3218 = some suffix3218 := by decide +kernel

private theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix3218 = some suffix3218 := by decide +kernel

private theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix3218 = some suffix3219 := by decide +kernel

private theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix3219 = some suffix3370 := by decide +kernel

private theorem ok_root_8_8_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_7.l T3_8.l T4_8.l T5_5.l suffix3371 = some suffix3372 := by decide +kernel

private theorem ok_root_8_8_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_7.l T3_8.l T4_8.l T5_5.r suffix3372 = some suffix3373 := by decide +kernel

private theorem ok_root_8_8_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_7.l T3_8.l T4_8.r T5_5.l suffix3373 = some suffix3373 := by decide +kernel

private theorem ok_root_8_8_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_7.l T3_8.l T4_8.r T5_5.r suffix3373 = some suffix3373 := by decide +kernel

private theorem ok_root_8_8_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_7.l T3_8.r T4_8.l T5_5.l suffix3373 = some suffix3385 := by decide +kernel

private theorem ok_root_8_8_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_7.l T3_8.r T4_8.l T5_5.r suffix3385 = some suffix3386 := by decide +kernel

private theorem ok_root_8_8_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_7.l T3_8.r T4_8.r T5_5.l suffix3386 = some suffix3387 := by decide +kernel

private theorem ok_root_8_8_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_7.l T3_8.r T4_8.r T5_5.r suffix3387 = some suffix3388 := by decide +kernel

private theorem ok_root_8_8_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_7.r T3_8.l T4_8.l T5_5.l suffix3388 = some suffix3400 := by decide +kernel

private theorem ok_root_8_8_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_7.r T3_8.l T4_8.l T5_5.r suffix3400 = some suffix3401 := by decide +kernel

private theorem ok_root_8_8_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_7.r T3_8.l T4_8.r T5_5.l suffix3401 = some suffix3402 := by decide +kernel

private theorem ok_root_8_8_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_7.r T3_8.l T4_8.r T5_5.r suffix3402 = some suffix3402 := by decide +kernel

private theorem ok_root_8_8_5_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_8.l.l T5_5.l.l suffix3403 = some suffix3436 := by decide +kernel

private theorem ok_root_8_8_5_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_8.l.l T5_5.l.r suffix3436 = some suffix3437 := by decide +kernel

private theorem ok_root_8_8_5_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_8.l.r T5_5.l.l suffix3437 = some suffix3438 := by decide +kernel

private theorem ok_root_8_8_5_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_8.l.r T5_5.l.r suffix3438 = some suffix3439 := by decide +kernel

private theorem ok_root_8_8_5_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_8.l.l T5_5.l.l suffix3439 = some suffix3472 := by decide +kernel

private theorem ok_root_8_8_5_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_8.l.l T5_5.l.r suffix3472 = some suffix3504 := by decide +kernel

private theorem ok_root_8_8_5_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_8.l.r T5_5.l.l suffix3504 = some suffix3505 := by decide +kernel

private theorem ok_root_8_8_5_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_8.l.r T5_5.l.r suffix3505 = some suffix3530 := by decide +kernel

private theorem ok_root_8_8_5_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_8.l.l T5_5.l.l suffix3530 = some suffix3563 := by decide +kernel

private theorem ok_root_8_8_5_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_8.l.l T5_5.l.r suffix3563 = some suffix3594 := by decide +kernel

private theorem ok_root_8_8_5_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_8.l.r T5_5.l.l suffix3594 = some suffix3595 := by decide +kernel

private theorem ok_root_8_8_5_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_8.l.r T5_5.l.r suffix3595 = some suffix3596 := by decide +kernel

private theorem ok_root_8_8_5_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_8.l.l T5_5.l.l suffix3596 = some suffix3629 := by decide +kernel

private theorem ok_root_8_8_5_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_8.l.l T5_5.l.r suffix3629 = some suffix3662 := by decide +kernel

private theorem ok_root_8_8_5_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_8.l.r T5_5.l.l suffix3662 = some suffix3695 := by decide +kernel

private theorem ok_root_8_8_5_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_8.l.r T5_5.l.r suffix3695 = some suffix3728 := by decide +kernel

private theorem ok_root_8_8_5_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_8.l.l T5_5.l.l suffix3728 = some suffix3729 := by decide +kernel

private theorem ok_root_8_8_5_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_8.l.l T5_5.l.r suffix3729 = some suffix3730 := by decide +kernel

private theorem ok_root_8_8_5_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_8.l.r T5_5.l.l suffix3730 = some suffix3731 := by decide +kernel

private theorem ok_root_8_8_5_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_8.l.r T5_5.l.r suffix3731 = some suffix3732 := by decide +kernel

private theorem ok_root_8_8_5_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_8.l.l T5_5.l.l suffix3732 = some suffix3733 := by decide +kernel

private theorem ok_root_8_8_5_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_8.l.l T5_5.l.r suffix3733 = some suffix3734 := by decide +kernel

private theorem ok_root_8_8_5_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_8.l.r T5_5.l.l suffix3734 = some suffix3735 := by decide +kernel

private theorem ok_root_8_8_5_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_8.l.r T5_5.l.r suffix3735 = some suffix3736 := by decide +kernel

private theorem ok_root_8_8_5_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_8.l.l T5_5.l.l suffix3736 = some suffix3737 := by decide +kernel

private theorem ok_root_8_8_5_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_8.l.l T5_5.l.r suffix3737 = some suffix3738 := by decide +kernel

private theorem ok_root_8_8_5_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_8.l.r T5_5.l.l suffix3738 = some suffix3739 := by decide +kernel

private theorem ok_root_8_8_5_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_8.l.r T5_5.l.r suffix3739 = some suffix3740 := by decide +kernel

private theorem ok_root_8_8_5_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_8.l.l T5_5.l.l suffix3740 = some suffix3773 := by decide +kernel

private theorem ok_root_8_8_5_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_8.l.l T5_5.l.r suffix3773 = some suffix3774 := by decide +kernel

private theorem ok_root_8_8_5_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_8.l.r T5_5.l.l suffix3774 = some suffix3775 := by decide +kernel

private theorem ok_root_8_8_5_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_8.l.r T5_5.l.r suffix3775 = some suffix3776 := by decide +kernel

private theorem ok_root_8_8_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_7.r T3_8.r T4_8.l T5_5.l suffix3402 = some suffix3776 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_7.r T3_8.r T4_8.l T5_5.l suffix3403 = some suffix3776
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3530)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3439)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
            · exact ok_root_8_8_5_b12_b0
            · exact ok_root_8_8_5_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
            · exact ok_root_8_8_5_b12_b2
            · exact ok_root_8_8_5_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
            · exact ok_root_8_8_5_b12_b4
            · exact ok_root_8_8_5_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
            · exact ok_root_8_8_5_b12_b6
            · exact ok_root_8_8_5_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3563)
            · exact ok_root_8_8_5_b12_b8
            · exact ok_root_8_8_5_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3595)
            · exact ok_root_8_8_5_b12_b10
            · exact ok_root_8_8_5_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3629)
            · exact ok_root_8_8_5_b12_b12
            · exact ok_root_8_8_5_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3695)
            · exact ok_root_8_8_5_b12_b14
            · exact ok_root_8_8_5_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3732)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_8_8_5_b12_b16
            · exact ok_root_8_8_5_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3731)
            · exact ok_root_8_8_5_b12_b18
            · exact ok_root_8_8_5_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3733)
            · exact ok_root_8_8_5_b12_b20
            · exact ok_root_8_8_5_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3735)
            · exact ok_root_8_8_5_b12_b22
            · exact ok_root_8_8_5_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3737)
            · exact ok_root_8_8_5_b12_b24
            · exact ok_root_8_8_5_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3739)
            · exact ok_root_8_8_5_b12_b26
            · exact ok_root_8_8_5_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3773)
            · exact ok_root_8_8_5_b12_b28
            · exact ok_root_8_8_5_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
            · exact ok_root_8_8_5_b12_b30
            · exact ok_root_8_8_5_b12_b31

private theorem ok_root_8_8_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_7.r T3_8.r T4_8.l T5_5.r suffix3776 = some suffix3792 := by decide +kernel

private theorem ok_root_8_8_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_7.r T3_8.r T4_8.r T5_5.l suffix3792 = some suffix3806 := by decide +kernel

private theorem ok_root_8_8_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_7.r T3_8.r T4_8.r T5_5.r suffix3806 = some suffix3810 := by decide +kernel

private theorem ok_root_8_8_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_7.l T3_8.l T4_8.l T5_5.l suffix3810 = some suffix3810 := by decide +kernel

private theorem ok_root_8_8_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_7.l T3_8.l T4_8.l T5_5.r suffix3810 = some suffix3810 := by decide +kernel

private theorem ok_root_8_8_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_7.l T3_8.l T4_8.r T5_5.l suffix3810 = some suffix3810 := by decide +kernel

private theorem ok_root_8_8_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_7.l T3_8.l T4_8.r T5_5.r suffix3810 = some suffix3810 := by decide +kernel

private theorem ok_root_8_8_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_7.l T3_8.r T4_8.l T5_5.l suffix3810 = some suffix3811 := by decide +kernel

private theorem ok_root_8_8_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_7.l T3_8.r T4_8.l T5_5.r suffix3811 = some suffix3811 := by decide +kernel

private theorem ok_root_8_8_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_7.l T3_8.r T4_8.r T5_5.l suffix3811 = some suffix3811 := by decide +kernel

private theorem ok_root_8_8_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_7.l T3_8.r T4_8.r T5_5.r suffix3811 = some suffix3811 := by decide +kernel

private theorem ok_root_8_8_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_7.r T3_8.l T4_8.l T5_5.l suffix3811 = some suffix3812 := by decide +kernel

private theorem ok_root_8_8_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_7.r T3_8.l T4_8.l T5_5.r suffix3812 = some suffix3812 := by decide +kernel

private theorem ok_root_8_8_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_7.r T3_8.l T4_8.r T5_5.l suffix3812 = some suffix3812 := by decide +kernel

private theorem ok_root_8_8_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_7.r T3_8.l T4_8.r T5_5.r suffix3812 = some suffix3812 := by decide +kernel

private theorem ok_root_8_8_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_7.r T3_8.r T4_8.l T5_5.l suffix3812 = some suffix3820 := by decide +kernel

private theorem ok_root_8_8_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_7.r T3_8.r T4_8.l T5_5.r suffix3820 = some suffix3821 := by decide +kernel

private theorem ok_root_8_8_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_7.r T3_8.r T4_8.r T5_5.l suffix3821 = some suffix3822 := by decide +kernel

private theorem ok_root_8_8_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_7.r T3_8.r T4_8.r T5_5.r suffix3822 = some suffix3823 := by decide +kernel

private theorem ok_root_8_8_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_8.v).add T4_8.v).add T5_5.v) T1_5 T2_7 T3_8 T4_8 T5_5 suffix3370 = some suffix3823 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_7 T3_8 T4_8 T5_5 suffix3371 = some suffix3823
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3388)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3372)
            · exact ok_root_8_8_5_b0
            · exact ok_root_8_8_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
            · exact ok_root_8_8_5_b2
            · exact ok_root_8_8_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3385)
            · exact ok_root_8_8_5_b4
            · exact ok_root_8_8_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3387)
            · exact ok_root_8_8_5_b6
            · exact ok_root_8_8_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_8_8_5_b8
            · exact ok_root_8_8_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
            · exact ok_root_8_8_5_b10
            · exact ok_root_8_8_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3776)
            · exact ok_root_8_8_5_b12
            · exact ok_root_8_8_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3806)
            · exact ok_root_8_8_5_b14
            · exact ok_root_8_8_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3811)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
            · exact ok_root_8_8_5_b16
            · exact ok_root_8_8_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
            · exact ok_root_8_8_5_b18
            · exact ok_root_8_8_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3811)
            · exact ok_root_8_8_5_b20
            · exact ok_root_8_8_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3811)
            · exact ok_root_8_8_5_b22
            · exact ok_root_8_8_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3812)
            · exact ok_root_8_8_5_b24
            · exact ok_root_8_8_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3812)
            · exact ok_root_8_8_5_b26
            · exact ok_root_8_8_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3820)
            · exact ok_root_8_8_5_b28
            · exact ok_root_8_8_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3822)
            · exact ok_root_8_8_5_b30
            · exact ok_root_8_8_5_b31

private theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix3823 = some suffix3825 := by decide +kernel

private theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix3825 = some suffix3825 := by decide +kernel

private theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix3825 = some suffix3825 := by decide +kernel

private theorem ok_root_8_8_9 : run_root_8_8 T5_9 suffix3825 = some suffix3825 := by decide +kernel

private theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix3825 = some suffix3825 := by decide +kernel

private theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix3825 = some suffix3825 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix3218 = some suffix3825 := by
  have h12 : allH [] run_root_8_8 suffix3825 = some suffix3825 := rfl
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

private theorem ok_root_8_9 : run_root_8 T4_9 suffix3825 = some suffix3828 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix3828 = some suffix3828 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix3828 = some suffix3828 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix453 = some suffix3828 := by
  have h12 : allH [] run_root_8 suffix3828 = some suffix3828 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_7.v).add T3_9.v).add v.v) T1_5 T2_7 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix3828 = some suffix3828 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix3828 = some suffix3828 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix3828 = some suffix3828 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix3828 = some suffix3828 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix3828 = some suffix3828 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix3828 = some suffix3828 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix3828 = some suffix3830 := by decide +kernel

private noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_9.v).add T4_7.v).add v.v) T1_5 T2_7 T3_9 T4_7 v

private theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix3830 = some suffix3830 := by decide +kernel

private theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix3830 = some suffix3830 := by decide +kernel

private theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix3830 = some suffix3830 := by decide +kernel

private theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix3830 = some suffix3831 := by decide +kernel

private theorem ok_root_9_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.l T3_9.l T4_7.l T5_4.l suffix3832 = some suffix3832 := by decide +kernel

private theorem ok_root_9_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.l T3_9.l T4_7.l T5_4.r suffix3832 = some suffix3832 := by decide +kernel

private theorem ok_root_9_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.l T3_9.l T4_7.r T5_4.l suffix3832 = some suffix3832 := by decide +kernel

private theorem ok_root_9_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.l T3_9.l T4_7.r T5_4.r suffix3832 = some suffix3835 := by decide +kernel

private theorem ok_root_9_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.l T3_9.r T4_7.l T5_4.l suffix3835 = some suffix3835 := by decide +kernel

private theorem ok_root_9_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.l T3_9.r T4_7.l T5_4.r suffix3835 = some suffix3835 := by decide +kernel

private theorem ok_root_9_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.l T3_9.r T4_7.r T5_4.l suffix3835 = some suffix3835 := by decide +kernel

private theorem ok_root_9_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.l T3_9.r T4_7.r T5_4.r suffix3835 = some suffix3835 := by decide +kernel

private theorem ok_root_9_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.r T3_9.l T4_7.l T5_4.l suffix3835 = some suffix3840 := by decide +kernel

private theorem ok_root_9_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.r T3_9.l T4_7.l T5_4.r suffix3840 = some suffix3849 := by decide +kernel

private theorem ok_root_9_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.r T3_9.l T4_7.r T5_4.l suffix3849 = some suffix3859 := by decide +kernel

private theorem ok_root_9_7_4_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.l suffix3860 = some suffix3861 := by decide +kernel

private theorem ok_root_9_7_4_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.r suffix3861 = some suffix3862 := by decide +kernel

private theorem ok_root_9_7_4_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.l suffix3862 = some suffix3863 := by decide +kernel

private theorem ok_root_9_7_4_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.r suffix3863 = some suffix3864 := by decide +kernel

private theorem ok_root_9_7_4_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.l suffix3864 = some suffix3865 := by decide +kernel

private theorem ok_root_9_7_4_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.r suffix3865 = some suffix3866 := by decide +kernel

private theorem ok_root_9_7_4_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.l suffix3866 = some suffix3867 := by decide +kernel

private theorem ok_root_9_7_4_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.r suffix3867 = some suffix3868 := by decide +kernel

private theorem ok_root_9_7_4_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.l suffix3868 = some suffix3901 := by decide +kernel

private theorem ok_root_9_7_4_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.r suffix3901 = some suffix3934 := by decide +kernel

private theorem ok_root_9_7_4_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.l suffix3934 = some suffix3967 := by decide +kernel

private theorem ok_root_9_7_4_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.r suffix3967 = some suffix4000 := by decide +kernel

private theorem ok_root_9_7_4_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.l suffix4000 = some suffix4001 := by decide +kernel

private theorem ok_root_9_7_4_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.r suffix4001 = some suffix4002 := by decide +kernel

private theorem ok_root_9_7_4_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.l suffix4002 = some suffix4003 := by decide +kernel

private theorem ok_root_9_7_4_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.r suffix4003 = some suffix4034 := by decide +kernel

private theorem ok_root_9_7_4_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.l suffix4034 = some suffix4035 := by decide +kernel

private theorem ok_root_9_7_4_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.r suffix4035 = some suffix4036 := by decide +kernel

private theorem ok_root_9_7_4_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.l suffix4036 = some suffix4037 := by decide +kernel

private theorem ok_root_9_7_4_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.r suffix4037 = some suffix4038 := by decide +kernel

private theorem ok_root_9_7_4_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.l suffix4038 = some suffix4038 := by decide +kernel

private theorem ok_root_9_7_4_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.r suffix4038 = some suffix4038 := by decide +kernel

private theorem ok_root_9_7_4_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.l suffix4038 = some suffix4038 := by decide +kernel

private theorem ok_root_9_7_4_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.r suffix4038 = some suffix4038 := by decide +kernel

private theorem ok_root_9_7_4_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.l suffix4038 = some suffix4058 := by decide +kernel

private theorem ok_root_9_7_4_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.r suffix4058 = some suffix4081 := by decide +kernel

private theorem ok_root_9_7_4_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.l suffix4081 = some suffix4104 := by decide +kernel

private theorem ok_root_9_7_4_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.r suffix4104 = some suffix4137 := by decide +kernel

private theorem ok_root_9_7_4_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.l suffix4137 = some suffix4138 := by decide +kernel

private theorem ok_root_9_7_4_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.r suffix4138 = some suffix4139 := by decide +kernel

private theorem ok_root_9_7_4_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.l suffix4139 = some suffix4140 := by decide +kernel

private theorem ok_root_9_7_4_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.r suffix4140 = some suffix4141 := by decide +kernel

private theorem ok_root_9_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.r T3_9.l T4_7.r T5_4.r suffix3859 = some suffix4141 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_7.r T3_9.l T4_7.r T5_4.r suffix3860 = some suffix4141
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4034)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3868)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3864)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3861)
            · exact ok_root_9_7_4_b11_b0
            · exact ok_root_9_7_4_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3863)
            · exact ok_root_9_7_4_b11_b2
            · exact ok_root_9_7_4_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3865)
            · exact ok_root_9_7_4_b11_b4
            · exact ok_root_9_7_4_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3867)
            · exact ok_root_9_7_4_b11_b6
            · exact ok_root_9_7_4_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3901)
            · exact ok_root_9_7_4_b11_b8
            · exact ok_root_9_7_4_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3967)
            · exact ok_root_9_7_4_b11_b10
            · exact ok_root_9_7_4_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4001)
            · exact ok_root_9_7_4_b11_b12
            · exact ok_root_9_7_4_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4003)
            · exact ok_root_9_7_4_b11_b14
            · exact ok_root_9_7_4_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4035)
            · exact ok_root_9_7_4_b11_b16
            · exact ok_root_9_7_4_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4037)
            · exact ok_root_9_7_4_b11_b18
            · exact ok_root_9_7_4_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
            · exact ok_root_9_7_4_b11_b20
            · exact ok_root_9_7_4_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
            · exact ok_root_9_7_4_b11_b22
            · exact ok_root_9_7_4_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4058)
            · exact ok_root_9_7_4_b11_b24
            · exact ok_root_9_7_4_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4104)
            · exact ok_root_9_7_4_b11_b26
            · exact ok_root_9_7_4_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
            · exact ok_root_9_7_4_b11_b28
            · exact ok_root_9_7_4_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
            · exact ok_root_9_7_4_b11_b30
            · exact ok_root_9_7_4_b11_b31

private theorem ok_root_9_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.r T3_9.r T4_7.l T5_4.l suffix4141 = some suffix4141 := by decide +kernel

private theorem ok_root_9_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.r T3_9.r T4_7.l T5_4.r suffix4141 = some suffix4141 := by decide +kernel

private theorem ok_root_9_7_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.r T3_9.r T4_7.r T5_4.l suffix4141 = some suffix4142 := by decide +kernel

private theorem ok_root_9_7_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.r T3_9.r T4_7.r T5_4.r suffix4142 = some suffix4146 := by decide +kernel

private theorem ok_root_9_7_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_7.l T3_9.l T4_7.l T5_4.l suffix4146 = some suffix4146 := by decide +kernel

private theorem ok_root_9_7_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_7.l T3_9.l T4_7.l T5_4.r suffix4146 = some suffix4146 := by decide +kernel

private theorem ok_root_9_7_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_7.l T3_9.l T4_7.r T5_4.l suffix4146 = some suffix4146 := by decide +kernel

private theorem ok_root_9_7_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_7.l T3_9.l T4_7.r T5_4.r suffix4146 = some suffix4146 := by decide +kernel

private theorem ok_root_9_7_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_7.l T3_9.r T4_7.l T5_4.l suffix4146 = some suffix4146 := by decide +kernel

private theorem ok_root_9_7_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_7.l T3_9.r T4_7.l T5_4.r suffix4146 = some suffix4146 := by decide +kernel

private theorem ok_root_9_7_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_7.l T3_9.r T4_7.r T5_4.l suffix4146 = some suffix4146 := by decide +kernel

private theorem ok_root_9_7_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_7.l T3_9.r T4_7.r T5_4.r suffix4146 = some suffix4146 := by decide +kernel

private theorem ok_root_9_7_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_7.r T3_9.l T4_7.l T5_4.l suffix4146 = some suffix4146 := by decide +kernel

private theorem ok_root_9_7_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_7.r T3_9.l T4_7.l T5_4.r suffix4146 = some suffix4147 := by decide +kernel

private theorem ok_root_9_7_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_7.r T3_9.l T4_7.r T5_4.l suffix4147 = some suffix4148 := by decide +kernel

private theorem ok_root_9_7_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_7.r T3_9.l T4_7.r T5_4.r suffix4148 = some suffix4154 := by decide +kernel

private theorem ok_root_9_7_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_7.r T3_9.r T4_7.l T5_4.l suffix4154 = some suffix4154 := by decide +kernel

private theorem ok_root_9_7_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_7.r T3_9.r T4_7.l T5_4.r suffix4154 = some suffix4154 := by decide +kernel

private theorem ok_root_9_7_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_7.r T3_9.r T4_7.r T5_4.l suffix4154 = some suffix4154 := by decide +kernel

private theorem ok_root_9_7_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_7.r T3_9.r T4_7.r T5_4.r suffix4154 = some suffix4154 := by decide +kernel

private theorem ok_root_9_7_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_9.v).add T4_7.v).add T5_4.v) T1_5 T2_7 T3_9 T4_7 T5_4 suffix3831 = some suffix4154 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_7 T3_9 T4_7 T5_4 suffix3832 = some suffix4154
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3832)
            · exact ok_root_9_7_4_b0
            · exact ok_root_9_7_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3832)
            · exact ok_root_9_7_4_b2
            · exact ok_root_9_7_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
            · exact ok_root_9_7_4_b4
            · exact ok_root_9_7_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
            · exact ok_root_9_7_4_b6
            · exact ok_root_9_7_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3840)
            · exact ok_root_9_7_4_b8
            · exact ok_root_9_7_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3859)
            · exact ok_root_9_7_4_b10
            · exact ok_root_9_7_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
            · exact ok_root_9_7_4_b12
            · exact ok_root_9_7_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4142)
            · exact ok_root_9_7_4_b14
            · exact ok_root_9_7_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
            · exact ok_root_9_7_4_b16
            · exact ok_root_9_7_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
            · exact ok_root_9_7_4_b18
            · exact ok_root_9_7_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
            · exact ok_root_9_7_4_b20
            · exact ok_root_9_7_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
            · exact ok_root_9_7_4_b22
            · exact ok_root_9_7_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4154)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
            · exact ok_root_9_7_4_b24
            · exact ok_root_9_7_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4148)
            · exact ok_root_9_7_4_b26
            · exact ok_root_9_7_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4154)
            · exact ok_root_9_7_4_b28
            · exact ok_root_9_7_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4154)
            · exact ok_root_9_7_4_b30
            · exact ok_root_9_7_4_b31

private theorem ok_root_9_7_5 : run_root_9_7 T5_5 suffix4154 = some suffix4276 := by decide +kernel

private theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_9_7_8 : run_root_9_7 T5_8 suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix3830 = some suffix4276 := by
  have h12 : allH [] run_root_9_7 suffix4276 = some suffix4276 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_9.v).add T4_8.v).add v.v) T1_5 T2_7 T3_9 T4_8 v

private theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix4276 = some suffix4276 := by decide +kernel

private theorem ok_root_9_8_4 : run_root_9_8 T5_4 suffix4276 = some suffix4484 := by decide +kernel

private theorem ok_root_9_8_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_7.l T3_9.l T4_8.l T5_5.l suffix4485 = some suffix4486 := by decide +kernel

private theorem ok_root_9_8_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_7.l T3_9.l T4_8.l T5_5.r suffix4486 = some suffix4487 := by decide +kernel

private theorem ok_root_9_8_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_7.l T3_9.l T4_8.r T5_5.l suffix4487 = some suffix4488 := by decide +kernel

private theorem ok_root_9_8_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_7.l T3_9.l T4_8.r T5_5.r suffix4488 = some suffix4489 := by decide +kernel

private theorem ok_root_9_8_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_7.l T3_9.r T4_8.l T5_5.l suffix4489 = some suffix4489 := by decide +kernel

private theorem ok_root_9_8_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_7.l T3_9.r T4_8.l T5_5.r suffix4489 = some suffix4489 := by decide +kernel

private theorem ok_root_9_8_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_7.l T3_9.r T4_8.r T5_5.l suffix4489 = some suffix4489 := by decide +kernel

private theorem ok_root_9_8_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_7.l T3_9.r T4_8.r T5_5.r suffix4489 = some suffix4489 := by decide +kernel

private theorem ok_root_9_8_5_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.l T3_9.l.l T4_8.l.l T5_5.l.l suffix4490 = some suffix4491 := by decide +kernel

private theorem ok_root_9_8_5_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.l T3_9.l.l T4_8.l.l T5_5.l.r suffix4491 = some suffix4492 := by decide +kernel

private theorem ok_root_9_8_5_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.l T3_9.l.l T4_8.l.r T5_5.l.l suffix4492 = some suffix4493 := by decide +kernel

private theorem ok_root_9_8_5_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.l T3_9.l.l T4_8.l.r T5_5.l.r suffix4493 = some suffix4494 := by decide +kernel

private theorem ok_root_9_8_5_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.l T3_9.l.r T4_8.l.l T5_5.l.l suffix4494 = some suffix4495 := by decide +kernel

private theorem ok_root_9_8_5_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.l T3_9.l.r T4_8.l.l T5_5.l.r suffix4495 = some suffix4496 := by decide +kernel

private theorem ok_root_9_8_5_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.l T3_9.l.r T4_8.l.r T5_5.l.l suffix4496 = some suffix4497 := by decide +kernel

private theorem ok_root_9_8_5_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.l T3_9.l.r T4_8.l.r T5_5.l.r suffix4497 = some suffix4498 := by decide +kernel

private theorem ok_root_9_8_5_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.r T3_9.l.l T4_8.l.l T5_5.l.l suffix4498 = some suffix4531 := by decide +kernel

private theorem ok_root_9_8_5_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.r T3_9.l.l T4_8.l.l T5_5.l.r suffix4531 = some suffix4564 := by decide +kernel

private theorem ok_root_9_8_5_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.r T3_9.l.l T4_8.l.r T5_5.l.l suffix4564 = some suffix4597 := by decide +kernel

private theorem ok_root_9_8_5_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.r T3_9.l.l T4_8.l.r T5_5.l.r suffix4597 = some suffix4630 := by decide +kernel

private theorem ok_root_9_8_5_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.r T3_9.l.r T4_8.l.l T5_5.l.l suffix4630 = some suffix4663 := by decide +kernel

private theorem ok_root_9_8_5_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.r T3_9.l.r T4_8.l.l T5_5.l.r suffix4663 = some suffix4694 := by decide +kernel

private theorem ok_root_9_8_5_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_7.r.r T3_9.l.r T4_8.l.r T5_5.l.l suffix4694 = some suffix4727 := by decide +kernel

private theorem ok_root_9_8_5_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_7.r.r T3_9.l.r T4_8.l.r T5_5.l.r suffix4727 = some suffix4760 := by decide +kernel

private theorem ok_root_9_8_5_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.l T3_9.l.l T4_8.l.l T5_5.l.l suffix4760 = some suffix4761 := by decide +kernel

private theorem ok_root_9_8_5_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.l T3_9.l.l T4_8.l.l T5_5.l.r suffix4761 = some suffix4762 := by decide +kernel

private theorem ok_root_9_8_5_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.l T3_9.l.l T4_8.l.r T5_5.l.l suffix4762 = some suffix4763 := by decide +kernel

private theorem ok_root_9_8_5_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.l T3_9.l.l T4_8.l.r T5_5.l.r suffix4763 = some suffix4764 := by decide +kernel

private theorem ok_root_9_8_5_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.l T3_9.l.r T4_8.l.l T5_5.l.l suffix4764 = some suffix4765 := by decide +kernel

private theorem ok_root_9_8_5_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.l T3_9.l.r T4_8.l.l T5_5.l.r suffix4765 = some suffix4765 := by decide +kernel

private theorem ok_root_9_8_5_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.l T3_9.l.r T4_8.l.r T5_5.l.l suffix4765 = some suffix4766 := by decide +kernel

private theorem ok_root_9_8_5_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.l T3_9.l.r T4_8.l.r T5_5.l.r suffix4766 = some suffix4767 := by decide +kernel

private theorem ok_root_9_8_5_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.r T3_9.l.l T4_8.l.l T5_5.l.l suffix4767 = some suffix4800 := by decide +kernel

private theorem ok_root_9_8_5_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.r T3_9.l.l T4_8.l.l T5_5.l.r suffix4800 = some suffix4801 := by decide +kernel

private theorem ok_root_9_8_5_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.r T3_9.l.l T4_8.l.r T5_5.l.l suffix4801 = some suffix4802 := by decide +kernel

private theorem ok_root_9_8_5_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.r T3_9.l.l T4_8.l.r T5_5.l.r suffix4802 = some suffix4803 := by decide +kernel

private theorem ok_root_9_8_5_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.r T3_9.l.r T4_8.l.l T5_5.l.l suffix4803 = some suffix4804 := by decide +kernel

private theorem ok_root_9_8_5_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.r T3_9.l.r T4_8.l.l T5_5.l.r suffix4804 = some suffix4805 := by decide +kernel

private theorem ok_root_9_8_5_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_7.r.r T3_9.l.r T4_8.l.r T5_5.l.l suffix4805 = some suffix4806 := by decide +kernel

private theorem ok_root_9_8_5_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_7.r.r T3_9.l.r T4_8.l.r T5_5.l.r suffix4806 = some suffix4807 := by decide +kernel

private theorem ok_root_9_8_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_7.r T3_9.l T4_8.l T5_5.l suffix4489 = some suffix4807 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_7.r T3_9.l T4_8.l T5_5.l suffix4490 = some suffix4807
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4760)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4498)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4494)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
            · exact ok_root_9_8_5_b8_b0
            · exact ok_root_9_8_5_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4493)
            · exact ok_root_9_8_5_b8_b2
            · exact ok_root_9_8_5_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4495)
            · exact ok_root_9_8_5_b8_b4
            · exact ok_root_9_8_5_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4497)
            · exact ok_root_9_8_5_b8_b6
            · exact ok_root_9_8_5_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4531)
            · exact ok_root_9_8_5_b8_b8
            · exact ok_root_9_8_5_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4597)
            · exact ok_root_9_8_5_b8_b10
            · exact ok_root_9_8_5_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4663)
            · exact ok_root_9_8_5_b8_b12
            · exact ok_root_9_8_5_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4727)
            · exact ok_root_9_8_5_b8_b14
            · exact ok_root_9_8_5_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4764)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4761)
            · exact ok_root_9_8_5_b8_b16
            · exact ok_root_9_8_5_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4763)
            · exact ok_root_9_8_5_b8_b18
            · exact ok_root_9_8_5_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4765)
            · exact ok_root_9_8_5_b8_b20
            · exact ok_root_9_8_5_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4766)
            · exact ok_root_9_8_5_b8_b22
            · exact ok_root_9_8_5_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4800)
            · exact ok_root_9_8_5_b8_b24
            · exact ok_root_9_8_5_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4802)
            · exact ok_root_9_8_5_b8_b26
            · exact ok_root_9_8_5_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4804)
            · exact ok_root_9_8_5_b8_b28
            · exact ok_root_9_8_5_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4806)
            · exact ok_root_9_8_5_b8_b30
            · exact ok_root_9_8_5_b8_b31

private theorem ok_root_9_8_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_7.r T3_9.l T4_8.l T5_5.r suffix4807 = some suffix4851 := by decide +kernel

private theorem ok_root_9_8_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_7.r T3_9.l T4_8.r T5_5.l suffix4851 = some suffix4974 := by decide +kernel

private theorem ok_root_9_8_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_7.r T3_9.l T4_8.r T5_5.r suffix4974 = some suffix5017 := by decide +kernel

private theorem ok_root_9_8_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_7.r T3_9.r T4_8.l T5_5.l suffix5017 = some suffix5030 := by decide +kernel

private theorem ok_root_9_8_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_7.r T3_9.r T4_8.l T5_5.r suffix5030 = some suffix5034 := by decide +kernel

private theorem ok_root_9_8_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_7.r T3_9.r T4_8.r T5_5.l suffix5034 = some suffix5057 := by decide +kernel

private theorem ok_root_9_8_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_7.r T3_9.r T4_8.r T5_5.r suffix5057 = some suffix5064 := by decide +kernel

private theorem ok_root_9_8_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_7.l T3_9.l T4_8.l T5_5.l suffix5064 = some suffix5064 := by decide +kernel

private theorem ok_root_9_8_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_7.l T3_9.l T4_8.l T5_5.r suffix5064 = some suffix5064 := by decide +kernel

private theorem ok_root_9_8_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_7.l T3_9.l T4_8.r T5_5.l suffix5064 = some suffix5064 := by decide +kernel

private theorem ok_root_9_8_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_7.l T3_9.l T4_8.r T5_5.r suffix5064 = some suffix5064 := by decide +kernel

private theorem ok_root_9_8_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_7.l T3_9.r T4_8.l T5_5.l suffix5064 = some suffix5064 := by decide +kernel

private theorem ok_root_9_8_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_7.l T3_9.r T4_8.l T5_5.r suffix5064 = some suffix5064 := by decide +kernel

private theorem ok_root_9_8_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_7.l T3_9.r T4_8.r T5_5.l suffix5064 = some suffix5064 := by decide +kernel

private theorem ok_root_9_8_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_7.l T3_9.r T4_8.r T5_5.r suffix5064 = some suffix5064 := by decide +kernel

private theorem ok_root_9_8_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_7.r T3_9.l T4_8.l T5_5.l suffix5064 = some suffix5073 := by decide +kernel

private theorem ok_root_9_8_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_7.r T3_9.l T4_8.l T5_5.r suffix5073 = some suffix5074 := by decide +kernel

private theorem ok_root_9_8_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_7.r T3_9.l T4_8.r T5_5.l suffix5074 = some suffix5075 := by decide +kernel

private theorem ok_root_9_8_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_7.r T3_9.l T4_8.r T5_5.r suffix5075 = some suffix5076 := by decide +kernel

private theorem ok_root_9_8_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_7.r T3_9.r T4_8.l T5_5.l suffix5076 = some suffix5077 := by decide +kernel

private theorem ok_root_9_8_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_7.r T3_9.r T4_8.l T5_5.r suffix5077 = some suffix5077 := by decide +kernel

private theorem ok_root_9_8_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_7.r T3_9.r T4_8.r T5_5.l suffix5077 = some suffix5078 := by decide +kernel

private theorem ok_root_9_8_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_7.r T3_9.r T4_8.r T5_5.r suffix5078 = some suffix5079 := by decide +kernel

private theorem ok_root_9_8_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_9.v).add T4_8.v).add T5_5.v) T1_5 T2_7 T3_9 T4_8 T5_5 suffix4484 = some suffix5079 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_7 T3_9 T4_8 T5_5 suffix4485 = some suffix5079
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4489)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4489)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4486)
            · exact ok_root_9_8_5_b0
            · exact ok_root_9_8_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4488)
            · exact ok_root_9_8_5_b2
            · exact ok_root_9_8_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4489)
            · exact ok_root_9_8_5_b4
            · exact ok_root_9_8_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4489)
            · exact ok_root_9_8_5_b6
            · exact ok_root_9_8_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5017)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4807)
            · exact ok_root_9_8_5_b8
            · exact ok_root_9_8_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
            · exact ok_root_9_8_5_b10
            · exact ok_root_9_8_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5030)
            · exact ok_root_9_8_5_b12
            · exact ok_root_9_8_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5057)
            · exact ok_root_9_8_5_b14
            · exact ok_root_9_8_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
            · exact ok_root_9_8_5_b16
            · exact ok_root_9_8_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
            · exact ok_root_9_8_5_b18
            · exact ok_root_9_8_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
            · exact ok_root_9_8_5_b20
            · exact ok_root_9_8_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
            · exact ok_root_9_8_5_b22
            · exact ok_root_9_8_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5073)
            · exact ok_root_9_8_5_b24
            · exact ok_root_9_8_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
            · exact ok_root_9_8_5_b26
            · exact ok_root_9_8_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
            · exact ok_root_9_8_5_b28
            · exact ok_root_9_8_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5078)
            · exact ok_root_9_8_5_b30
            · exact ok_root_9_8_5_b31

private theorem ok_root_9_8_6 : run_root_9_8 T5_6 suffix5079 = some suffix5083 := by decide +kernel

private theorem ok_root_9_8_7 : run_root_9_8 T5_7 suffix5083 = some suffix5083 := by decide +kernel

private theorem ok_root_9_8_8 : run_root_9_8 T5_8 suffix5083 = some suffix5083 := by decide +kernel

private theorem ok_root_9_8_9 : run_root_9_8 T5_9 suffix5083 = some suffix5083 := by decide +kernel

private theorem ok_root_9_8_10 : run_root_9_8 T5_10 suffix5083 = some suffix5083 := by decide +kernel

private theorem ok_root_9_8_11 : run_root_9_8 T5_11 suffix5083 = some suffix5083 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix4276 = some suffix5083 := by
  have h12 : allH [] run_root_9_8 suffix5083 = some suffix5083 := rfl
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

private theorem ok_root_9_9 : run_root_9 T4_9 suffix5083 = some suffix5091 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix5091 = some suffix5091 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix5091 = some suffix5091 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3828 = some suffix5091 := by
  have h12 : allH [] run_root_9 suffix5091 = some suffix5091 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix5091 = some suffix5102 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix5102 = some suffix5107 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_7.v) T1_5 T2_7 L3 L4 L5 suffix0 = some suffix5107 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_07

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_5_7 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_7 L3 L4 L5 hs_5_7 = true := by
  rw [Replay05_07.original]
  exact Replay05_07.checked
#print axioms sub2_5_7
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_5_7 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
