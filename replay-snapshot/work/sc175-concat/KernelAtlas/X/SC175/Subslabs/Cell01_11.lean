import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell01_11
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_11.v).add v.v) T1_1 T2_11 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix24 = some suffix195 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix195 = some suffix242 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix242 = some suffix271 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix271 = some suffix372 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix372 = some suffix391 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix391 = some suffix413 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix413 = some suffix468 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_11.v).add T3_8.v).add v.v) T1_1 T2_11 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix468 = some suffix471 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix471 = some suffix473 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix473 = some suffix501 := by decide +kernel

private noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_11.v).add T3_8.v).add T4_3.v).add v.v) T1_1 T2_11 T3_8 T4_3 v

private theorem ok_root_8_3_0 : run_root_8_3 T5_0 suffix501 = some suffix501 := by decide +kernel

private theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix501 = some suffix501 := by decide +kernel

private theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix501 = some suffix501 := by decide +kernel

private theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix501 = some suffix501 := by decide +kernel

private theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix501 = some suffix501 := by decide +kernel

private theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix501 = some suffix501 := by decide +kernel

private theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix501 = some suffix501 := by decide +kernel

private theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix501 = some suffix506 := by decide +kernel

private theorem ok_root_8_3_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.l T3_8.l T4_3.l T5_8.l suffix507 = some suffix514 := by decide +kernel

private theorem ok_root_8_3_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.l T3_8.l T4_3.l T5_8.r suffix514 = some suffix587 := by decide +kernel

private theorem ok_root_8_3_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.l T3_8.l T4_3.r T5_8.l suffix587 = some suffix591 := by decide +kernel

private theorem ok_root_8_3_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.l T3_8.l T4_3.r T5_8.r suffix591 = some suffix655 := by decide +kernel

private theorem ok_root_8_3_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.l T3_8.r T4_3.l T5_8.l suffix655 = some suffix658 := by decide +kernel

private theorem ok_root_8_3_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.l T3_8.r T4_3.l T5_8.r suffix658 = some suffix667 := by decide +kernel

private theorem ok_root_8_3_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.l T3_8.r T4_3.r T5_8.l suffix667 = some suffix668 := by decide +kernel

private theorem ok_root_8_3_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.l T3_8.r T4_3.r T5_8.r suffix668 = some suffix685 := by decide +kernel

private theorem ok_root_8_3_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.r T3_8.l T4_3.l T5_8.l suffix685 = some suffix776 := by decide +kernel

private theorem ok_root_8_3_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.r T3_8.l T4_3.l T5_8.r suffix776 = some suffix977 := by decide +kernel

private theorem ok_root_8_3_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.r T3_8.l T4_3.r T5_8.l suffix977 = some suffix994 := by decide +kernel

private theorem ok_root_8_3_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.r T3_8.l T4_3.r T5_8.r suffix994 = some suffix1248 := by decide +kernel

private theorem ok_root_8_3_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.r T3_8.r T4_3.l T5_8.l suffix1248 = some suffix1330 := by decide +kernel

private theorem ok_root_8_3_8_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.l suffix1331 = some suffix1332 := by decide +kernel

private theorem ok_root_8_3_8_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.r suffix1332 = some suffix1333 := by decide +kernel

private theorem ok_root_8_3_8_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.l suffix1333 = some suffix1366 := by decide +kernel

private theorem ok_root_8_3_8_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.r suffix1366 = some suffix1398 := by decide +kernel

private theorem ok_root_8_3_8_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.l suffix1398 = some suffix1399 := by decide +kernel

private theorem ok_root_8_3_8_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.r suffix1399 = some suffix1400 := by decide +kernel

private theorem ok_root_8_3_8_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.l suffix1400 = some suffix1401 := by decide +kernel

private theorem ok_root_8_3_8_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.r suffix1401 = some suffix1402 := by decide +kernel

private theorem ok_root_8_3_8_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.l suffix1402 = some suffix1403 := by decide +kernel

private theorem ok_root_8_3_8_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.r suffix1403 = some suffix1404 := by decide +kernel

private theorem ok_root_8_3_8_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.l suffix1404 = some suffix1437 := by decide +kernel

private theorem ok_root_8_3_8_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.r suffix1437 = some suffix1470 := by decide +kernel

private theorem ok_root_8_3_8_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.l suffix1470 = some suffix1471 := by decide +kernel

private theorem ok_root_8_3_8_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.r suffix1471 = some suffix1472 := by decide +kernel

private theorem ok_root_8_3_8_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.l suffix1472 = some suffix1505 := by decide +kernel

private theorem ok_root_8_3_8_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.r suffix1505 = some suffix1537 := by decide +kernel

private theorem ok_root_8_3_8_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.l suffix1537 = some suffix1538 := by decide +kernel

private theorem ok_root_8_3_8_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.r suffix1538 = some suffix1539 := by decide +kernel

private theorem ok_root_8_3_8_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.l suffix1539 = some suffix1540 := by decide +kernel

private theorem ok_root_8_3_8_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.r suffix1540 = some suffix1541 := by decide +kernel

private theorem ok_root_8_3_8_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.l suffix1541 = some suffix1541 := by decide +kernel

private theorem ok_root_8_3_8_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.r suffix1541 = some suffix1541 := by decide +kernel

private theorem ok_root_8_3_8_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.l suffix1541 = some suffix1542 := by decide +kernel

private theorem ok_root_8_3_8_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.r suffix1542 = some suffix1543 := by decide +kernel

private theorem ok_root_8_3_8_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.l suffix1543 = some suffix1544 := by decide +kernel

private theorem ok_root_8_3_8_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.r suffix1544 = some suffix1545 := by decide +kernel

private theorem ok_root_8_3_8_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.l suffix1545 = some suffix1572 := by decide +kernel

private theorem ok_root_8_3_8_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.r suffix1572 = some suffix1597 := by decide +kernel

private theorem ok_root_8_3_8_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.l suffix1597 = some suffix1598 := by decide +kernel

private theorem ok_root_8_3_8_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.r suffix1598 = some suffix1598 := by decide +kernel

private theorem ok_root_8_3_8_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.l suffix1598 = some suffix1618 := by decide +kernel

private theorem ok_root_8_3_8_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.r suffix1618 = some suffix1619 := by decide +kernel

private theorem ok_root_8_3_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.r T3_8.r T4_3.l T5_8.r suffix1330 = some suffix1619 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_11.r T3_8.r T4_3.l T5_8.r suffix1331 = some suffix1619
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1402)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1332)
            · exact ok_root_8_3_8_b13_b0
            · exact ok_root_8_3_8_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1366)
            · exact ok_root_8_3_8_b13_b2
            · exact ok_root_8_3_8_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
            · exact ok_root_8_3_8_b13_b4
            · exact ok_root_8_3_8_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
            · exact ok_root_8_3_8_b13_b6
            · exact ok_root_8_3_8_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1403)
            · exact ok_root_8_3_8_b13_b8
            · exact ok_root_8_3_8_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1437)
            · exact ok_root_8_3_8_b13_b10
            · exact ok_root_8_3_8_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1471)
            · exact ok_root_8_3_8_b13_b12
            · exact ok_root_8_3_8_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1505)
            · exact ok_root_8_3_8_b13_b14
            · exact ok_root_8_3_8_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1543)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1538)
            · exact ok_root_8_3_8_b13_b16
            · exact ok_root_8_3_8_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1540)
            · exact ok_root_8_3_8_b13_b18
            · exact ok_root_8_3_8_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1541)
            · exact ok_root_8_3_8_b13_b20
            · exact ok_root_8_3_8_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1542)
            · exact ok_root_8_3_8_b13_b22
            · exact ok_root_8_3_8_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1544)
            · exact ok_root_8_3_8_b13_b24
            · exact ok_root_8_3_8_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
            · exact ok_root_8_3_8_b13_b26
            · exact ok_root_8_3_8_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
            · exact ok_root_8_3_8_b13_b28
            · exact ok_root_8_3_8_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
            · exact ok_root_8_3_8_b13_b30
            · exact ok_root_8_3_8_b13_b31

private theorem ok_root_8_3_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.r T3_8.r T4_3.r T5_8.l suffix1619 = some suffix1694 := by decide +kernel

private theorem ok_root_8_3_8_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.l suffix1695 = some suffix1728 := by decide +kernel

private theorem ok_root_8_3_8_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.r suffix1728 = some suffix1761 := by decide +kernel

private theorem ok_root_8_3_8_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.l suffix1761 = some suffix1793 := by decide +kernel

private theorem ok_root_8_3_8_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.r suffix1793 = some suffix1826 := by decide +kernel

private theorem ok_root_8_3_8_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.l suffix1826 = some suffix1858 := by decide +kernel

private theorem ok_root_8_3_8_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.r suffix1858 = some suffix1891 := by decide +kernel

private theorem ok_root_8_3_8_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.l suffix1891 = some suffix1923 := by decide +kernel

private theorem ok_root_8_3_8_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.r suffix1923 = some suffix1956 := by decide +kernel

private theorem ok_root_8_3_8_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.l suffix1956 = some suffix1989 := by decide +kernel

private theorem ok_root_8_3_8_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.r suffix1989 = some suffix2022 := by decide +kernel

private theorem ok_root_8_3_8_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.l suffix2022 = some suffix2053 := by decide +kernel

private theorem ok_root_8_3_8_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.r suffix2053 = some suffix2086 := by decide +kernel

private theorem ok_root_8_3_8_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.l suffix2086 = some suffix2119 := by decide +kernel

private theorem ok_root_8_3_8_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.r suffix2119 = some suffix2152 := by decide +kernel

private theorem ok_root_8_3_8_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.l suffix2152 = some suffix2185 := by decide +kernel

private theorem ok_root_8_3_8_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.r suffix2185 = some suffix2218 := by decide +kernel

private theorem ok_root_8_3_8_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.l suffix2218 = some suffix2219 := by decide +kernel

private theorem ok_root_8_3_8_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.r suffix2219 = some suffix2244 := by decide +kernel

private theorem ok_root_8_3_8_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.l suffix2244 = some suffix2245 := by decide +kernel

private theorem ok_root_8_3_8_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.r suffix2245 = some suffix2246 := by decide +kernel

private theorem ok_root_8_3_8_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.l suffix2246 = some suffix2247 := by decide +kernel

private theorem ok_root_8_3_8_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.r suffix2247 = some suffix2248 := by decide +kernel

private theorem ok_root_8_3_8_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.l suffix2248 = some suffix2249 := by decide +kernel

private theorem ok_root_8_3_8_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.r suffix2249 = some suffix2250 := by decide +kernel

private theorem ok_root_8_3_8_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.l suffix2250 = some suffix2281 := by decide +kernel

private theorem ok_root_8_3_8_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.r suffix2281 = some suffix2314 := by decide +kernel

private theorem ok_root_8_3_8_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.l suffix2314 = some suffix2331 := by decide +kernel

private theorem ok_root_8_3_8_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.r suffix2331 = some suffix2364 := by decide +kernel

private theorem ok_root_8_3_8_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.l suffix2364 = some suffix2396 := by decide +kernel

private theorem ok_root_8_3_8_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.r suffix2396 = some suffix2429 := by decide +kernel

private theorem ok_root_8_3_8_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.l suffix2429 = some suffix2460 := by decide +kernel

private theorem ok_root_8_3_8_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.r suffix2460 = some suffix2493 := by decide +kernel

private theorem ok_root_8_3_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.r T3_8.r T4_3.r T5_8.r suffix1694 = some suffix2493 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_11.r T3_8.r T4_3.r T5_8.r suffix1695 = some suffix2493
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2218)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1956)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
            · exact ok_root_8_3_8_b15_b0
            · exact ok_root_8_3_8_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1793)
            · exact ok_root_8_3_8_b15_b2
            · exact ok_root_8_3_8_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1858)
            · exact ok_root_8_3_8_b15_b4
            · exact ok_root_8_3_8_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1923)
            · exact ok_root_8_3_8_b15_b6
            · exact ok_root_8_3_8_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2086)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
            · exact ok_root_8_3_8_b15_b8
            · exact ok_root_8_3_8_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2053)
            · exact ok_root_8_3_8_b15_b10
            · exact ok_root_8_3_8_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
            · exact ok_root_8_3_8_b15_b12
            · exact ok_root_8_3_8_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
            · exact ok_root_8_3_8_b15_b14
            · exact ok_root_8_3_8_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
            · exact ok_root_8_3_8_b15_b16
            · exact ok_root_8_3_8_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2245)
            · exact ok_root_8_3_8_b15_b18
            · exact ok_root_8_3_8_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2247)
            · exact ok_root_8_3_8_b15_b20
            · exact ok_root_8_3_8_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
            · exact ok_root_8_3_8_b15_b22
            · exact ok_root_8_3_8_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
            · exact ok_root_8_3_8_b15_b24
            · exact ok_root_8_3_8_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2331)
            · exact ok_root_8_3_8_b15_b26
            · exact ok_root_8_3_8_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2396)
            · exact ok_root_8_3_8_b15_b28
            · exact ok_root_8_3_8_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
            · exact ok_root_8_3_8_b15_b30
            · exact ok_root_8_3_8_b15_b31

private theorem ok_root_8_3_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.l T3_8.l T4_3.l T5_8.l suffix2493 = some suffix2493 := by decide +kernel

private theorem ok_root_8_3_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.l T3_8.l T4_3.l T5_8.r suffix2493 = some suffix2494 := by decide +kernel

private theorem ok_root_8_3_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.l T3_8.l T4_3.r T5_8.l suffix2494 = some suffix2494 := by decide +kernel

private theorem ok_root_8_3_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.l T3_8.l T4_3.r T5_8.r suffix2494 = some suffix2495 := by decide +kernel

private theorem ok_root_8_3_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.l T3_8.r T4_3.l T5_8.l suffix2495 = some suffix2495 := by decide +kernel

private theorem ok_root_8_3_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.l T3_8.r T4_3.l T5_8.r suffix2495 = some suffix2495 := by decide +kernel

private theorem ok_root_8_3_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.l T3_8.r T4_3.r T5_8.l suffix2495 = some suffix2495 := by decide +kernel

private theorem ok_root_8_3_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.l T3_8.r T4_3.r T5_8.r suffix2495 = some suffix2496 := by decide +kernel

private theorem ok_root_8_3_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.r T3_8.l T4_3.l T5_8.l suffix2496 = some suffix2497 := by decide +kernel

private theorem ok_root_8_3_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.r T3_8.l T4_3.l T5_8.r suffix2497 = some suffix2500 := by decide +kernel

private theorem ok_root_8_3_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.r T3_8.l T4_3.r T5_8.l suffix2500 = some suffix2500 := by decide +kernel

private theorem ok_root_8_3_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.r T3_8.l T4_3.r T5_8.r suffix2500 = some suffix2501 := by decide +kernel

private theorem ok_root_8_3_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.r T3_8.r T4_3.l T5_8.l suffix2501 = some suffix2503 := by decide +kernel

private theorem ok_root_8_3_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.r T3_8.r T4_3.l T5_8.r suffix2503 = some suffix2508 := by decide +kernel

private theorem ok_root_8_3_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.r T3_8.r T4_3.r T5_8.l suffix2508 = some suffix2511 := by decide +kernel

private theorem ok_root_8_3_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.r T3_8.r T4_3.r T5_8.r suffix2511 = some suffix2524 := by decide +kernel

private theorem ok_root_8_3_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_11.v).add T3_8.v).add T4_3.v).add T5_8.v) T1_1 T2_11 T3_8 T4_3 T5_8 suffix506 = some suffix2524 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_11 T3_8 T4_3 T5_8 suffix507 = some suffix2524
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix685)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
            · exact ok_root_8_3_8_b0
            · exact ok_root_8_3_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_8_3_8_b2
            · exact ok_root_8_3_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix658)
            · exact ok_root_8_3_8_b4
            · exact ok_root_8_3_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
            · exact ok_root_8_3_8_b6
            · exact ok_root_8_3_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
            · exact ok_root_8_3_8_b8
            · exact ok_root_8_3_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_8_3_8_b10
            · exact ok_root_8_3_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_8_3_8_b12
            · exact ok_root_8_3_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
            · exact ok_root_8_3_8_b14
            · exact ok_root_8_3_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
            · exact ok_root_8_3_8_b16
            · exact ok_root_8_3_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2494)
            · exact ok_root_8_3_8_b18
            · exact ok_root_8_3_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
            · exact ok_root_8_3_8_b20
            · exact ok_root_8_3_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
            · exact ok_root_8_3_8_b22
            · exact ok_root_8_3_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2497)
            · exact ok_root_8_3_8_b24
            · exact ok_root_8_3_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2500)
            · exact ok_root_8_3_8_b26
            · exact ok_root_8_3_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2503)
            · exact ok_root_8_3_8_b28
            · exact ok_root_8_3_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
            · exact ok_root_8_3_8_b30
            · exact ok_root_8_3_8_b31

private theorem ok_root_8_3_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.l T4_3.l T5_9.l suffix2525 = some suffix2528 := by decide +kernel

private theorem ok_root_8_3_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.l T4_3.l T5_9.r suffix2528 = some suffix2528 := by decide +kernel

private theorem ok_root_8_3_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.l T4_3.r T5_9.l suffix2528 = some suffix2540 := by decide +kernel

private theorem ok_root_8_3_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.l T4_3.r T5_9.r suffix2540 = some suffix2541 := by decide +kernel

private theorem ok_root_8_3_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.r T4_3.l T5_9.l suffix2541 = some suffix2542 := by decide +kernel

private theorem ok_root_8_3_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.r T4_3.l T5_9.r suffix2542 = some suffix2542 := by decide +kernel

private theorem ok_root_8_3_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.r T4_3.r T5_9.l suffix2542 = some suffix2555 := by decide +kernel

private theorem ok_root_8_3_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.r T4_3.r T5_9.r suffix2555 = some suffix2556 := by decide +kernel

private theorem ok_root_8_3_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.l T4_3.l T5_9.l suffix2556 = some suffix2568 := by decide +kernel

private theorem ok_root_8_3_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.l T4_3.l T5_9.r suffix2568 = some suffix2569 := by decide +kernel

private theorem ok_root_8_3_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.l T4_3.r T5_9.l suffix2569 = some suffix2672 := by decide +kernel

private theorem ok_root_8_3_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.l T4_3.r T5_9.r suffix2672 = some suffix2675 := by decide +kernel

private theorem ok_root_8_3_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.r T4_3.l T5_9.l suffix2675 = some suffix2688 := by decide +kernel

private theorem ok_root_8_3_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.r T4_3.l T5_9.r suffix2688 = some suffix2689 := by decide +kernel

private theorem ok_root_8_3_9_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.l T5_9.l.l suffix2690 = some suffix2723 := by decide +kernel

private theorem ok_root_8_3_9_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.l T5_9.l.r suffix2723 = some suffix2724 := by decide +kernel

private theorem ok_root_8_3_9_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.r T5_9.l.l suffix2724 = some suffix2757 := by decide +kernel

private theorem ok_root_8_3_9_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.r T5_9.l.r suffix2757 = some suffix2758 := by decide +kernel

private theorem ok_root_8_3_9_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.l T5_9.l.l suffix2758 = some suffix2785 := by decide +kernel

private theorem ok_root_8_3_9_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.l T5_9.l.r suffix2785 = some suffix2786 := by decide +kernel

private theorem ok_root_8_3_9_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.r T5_9.l.l suffix2786 = some suffix2819 := by decide +kernel

private theorem ok_root_8_3_9_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.r T5_9.l.r suffix2819 = some suffix2820 := by decide +kernel

private theorem ok_root_8_3_9_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.l T5_9.l.l suffix2820 = some suffix2853 := by decide +kernel

private theorem ok_root_8_3_9_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.l T5_9.l.r suffix2853 = some suffix2854 := by decide +kernel

private theorem ok_root_8_3_9_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.r T5_9.l.l suffix2854 = some suffix2887 := by decide +kernel

private theorem ok_root_8_3_9_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.r T5_9.l.r suffix2887 = some suffix2917 := by decide +kernel

private theorem ok_root_8_3_9_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.l T5_9.l.l suffix2917 = some suffix2950 := by decide +kernel

private theorem ok_root_8_3_9_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.l T5_9.l.r suffix2950 = some suffix2951 := by decide +kernel

private theorem ok_root_8_3_9_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.r T5_9.l.l suffix2951 = some suffix2984 := by decide +kernel

private theorem ok_root_8_3_9_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.r T5_9.l.r suffix2984 = some suffix3017 := by decide +kernel

private theorem ok_root_8_3_9_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.l T5_9.l.l suffix3017 = some suffix3018 := by decide +kernel

private theorem ok_root_8_3_9_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.l T5_9.l.r suffix3018 = some suffix3019 := by decide +kernel

private theorem ok_root_8_3_9_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.r T5_9.l.l suffix3019 = some suffix3020 := by decide +kernel

private theorem ok_root_8_3_9_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.r T5_9.l.r suffix3020 = some suffix3021 := by decide +kernel

private theorem ok_root_8_3_9_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.l T5_9.l.l suffix3021 = some suffix3022 := by decide +kernel

private theorem ok_root_8_3_9_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.l T5_9.l.r suffix3022 = some suffix3023 := by decide +kernel

private theorem ok_root_8_3_9_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.r T5_9.l.l suffix3023 = some suffix3024 := by decide +kernel

private theorem ok_root_8_3_9_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.r T5_9.l.r suffix3024 = some suffix3025 := by decide +kernel

private theorem ok_root_8_3_9_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.l T5_9.l.l suffix3025 = some suffix3026 := by decide +kernel

private theorem ok_root_8_3_9_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.l T5_9.l.r suffix3026 = some suffix3027 := by decide +kernel

private theorem ok_root_8_3_9_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.r T5_9.l.l suffix3027 = some suffix3057 := by decide +kernel

private theorem ok_root_8_3_9_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.r T5_9.l.r suffix3057 = some suffix3058 := by decide +kernel

private theorem ok_root_8_3_9_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.l T5_9.l.l suffix3058 = some suffix3059 := by decide +kernel

private theorem ok_root_8_3_9_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.l T5_9.l.r suffix3059 = some suffix3060 := by decide +kernel

private theorem ok_root_8_3_9_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.r T5_9.l.l suffix3060 = some suffix3093 := by decide +kernel

private theorem ok_root_8_3_9_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.r T5_9.l.r suffix3093 = some suffix3094 := by decide +kernel

private theorem ok_root_8_3_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.r T4_3.r T5_9.l suffix2689 = some suffix3094 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_11.r T3_8.r T4_3.r T5_9.l suffix2690 = some suffix3094
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3017)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2723)
            · exact ok_root_8_3_9_b14_b0
            · exact ok_root_8_3_9_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2757)
            · exact ok_root_8_3_9_b14_b2
            · exact ok_root_8_3_9_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2785)
            · exact ok_root_8_3_9_b14_b4
            · exact ok_root_8_3_9_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2819)
            · exact ok_root_8_3_9_b14_b6
            · exact ok_root_8_3_9_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
            · exact ok_root_8_3_9_b14_b8
            · exact ok_root_8_3_9_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2887)
            · exact ok_root_8_3_9_b14_b10
            · exact ok_root_8_3_9_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2950)
            · exact ok_root_8_3_9_b14_b12
            · exact ok_root_8_3_9_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2984)
            · exact ok_root_8_3_9_b14_b14
            · exact ok_root_8_3_9_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3021)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3018)
            · exact ok_root_8_3_9_b14_b16
            · exact ok_root_8_3_9_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
            · exact ok_root_8_3_9_b14_b18
            · exact ok_root_8_3_9_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
            · exact ok_root_8_3_9_b14_b20
            · exact ok_root_8_3_9_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3024)
            · exact ok_root_8_3_9_b14_b22
            · exact ok_root_8_3_9_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3058)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
            · exact ok_root_8_3_9_b14_b24
            · exact ok_root_8_3_9_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3057)
            · exact ok_root_8_3_9_b14_b26
            · exact ok_root_8_3_9_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3059)
            · exact ok_root_8_3_9_b14_b28
            · exact ok_root_8_3_9_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3093)
            · exact ok_root_8_3_9_b14_b30
            · exact ok_root_8_3_9_b14_b31

private theorem ok_root_8_3_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.r T4_3.r T5_9.r suffix3094 = some suffix3103 := by decide +kernel

private theorem ok_root_8_3_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_11.l T3_8.l T4_3.l T5_9.l suffix3103 = some suffix3103 := by decide +kernel

private theorem ok_root_8_3_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_11.l T3_8.l T4_3.l T5_9.r suffix3103 = some suffix3103 := by decide +kernel

private theorem ok_root_8_3_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_11.l T3_8.l T4_3.r T5_9.l suffix3103 = some suffix3104 := by decide +kernel

private theorem ok_root_8_3_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_11.l T3_8.l T4_3.r T5_9.r suffix3104 = some suffix3104 := by decide +kernel

private theorem ok_root_8_3_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_11.l T3_8.r T4_3.l T5_9.l suffix3104 = some suffix3104 := by decide +kernel

private theorem ok_root_8_3_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_11.l T3_8.r T4_3.l T5_9.r suffix3104 = some suffix3104 := by decide +kernel

private theorem ok_root_8_3_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_11.l T3_8.r T4_3.r T5_9.l suffix3104 = some suffix3105 := by decide +kernel

private theorem ok_root_8_3_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_11.l T3_8.r T4_3.r T5_9.r suffix3105 = some suffix3105 := by decide +kernel

private theorem ok_root_8_3_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_11.r T3_8.l T4_3.l T5_9.l suffix3105 = some suffix3106 := by decide +kernel

private theorem ok_root_8_3_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_11.r T3_8.l T4_3.l T5_9.r suffix3106 = some suffix3106 := by decide +kernel

private theorem ok_root_8_3_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_11.r T3_8.l T4_3.r T5_9.l suffix3106 = some suffix3107 := by decide +kernel

private theorem ok_root_8_3_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_11.r T3_8.l T4_3.r T5_9.r suffix3107 = some suffix3107 := by decide +kernel

private theorem ok_root_8_3_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_11.r T3_8.r T4_3.l T5_9.l suffix3107 = some suffix3108 := by decide +kernel

private theorem ok_root_8_3_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_11.r T3_8.r T4_3.l T5_9.r suffix3108 = some suffix3108 := by decide +kernel

private theorem ok_root_8_3_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_11.r T3_8.r T4_3.r T5_9.l suffix3108 = some suffix3117 := by decide +kernel

private theorem ok_root_8_3_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_11.r T3_8.r T4_3.r T5_9.r suffix3117 = some suffix3118 := by decide +kernel

private theorem ok_root_8_3_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_11.v).add T3_8.v).add T4_3.v).add T5_9.v) T1_1 T2_11 T3_8 T4_3 T5_9 suffix2524 = some suffix3118 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_11 T3_8 T4_3 T5_9 suffix2525 = some suffix3118
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3103)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2528)
            · exact ok_root_8_3_9_b0
            · exact ok_root_8_3_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2540)
            · exact ok_root_8_3_9_b2
            · exact ok_root_8_3_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2542)
            · exact ok_root_8_3_9_b4
            · exact ok_root_8_3_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2555)
            · exact ok_root_8_3_9_b6
            · exact ok_root_8_3_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2568)
            · exact ok_root_8_3_9_b8
            · exact ok_root_8_3_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2672)
            · exact ok_root_8_3_9_b10
            · exact ok_root_8_3_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2689)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2688)
            · exact ok_root_8_3_9_b12
            · exact ok_root_8_3_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3094)
            · exact ok_root_8_3_9_b14
            · exact ok_root_8_3_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3105)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3103)
            · exact ok_root_8_3_9_b16
            · exact ok_root_8_3_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
            · exact ok_root_8_3_9_b18
            · exact ok_root_8_3_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
            · exact ok_root_8_3_9_b20
            · exact ok_root_8_3_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3105)
            · exact ok_root_8_3_9_b22
            · exact ok_root_8_3_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3106)
            · exact ok_root_8_3_9_b24
            · exact ok_root_8_3_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3107)
            · exact ok_root_8_3_9_b26
            · exact ok_root_8_3_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3108)
            · exact ok_root_8_3_9_b28
            · exact ok_root_8_3_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
            · exact ok_root_8_3_9_b30
            · exact ok_root_8_3_9_b31

private theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix3118 = some suffix3119 := by decide +kernel

private theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix3119 = some suffix3119 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix501 = some suffix3119 := by
  have h12 : allH [] run_root_8_3 suffix3119 = some suffix3119 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

private noncomputable def run_root_8_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_11.v).add T3_8.v).add T4_4.v).add v.v) T1_1 T2_11 T3_8 T4_4 v

private theorem ok_root_8_4_0 : run_root_8_4 T5_0 suffix3119 = some suffix3119 := by decide +kernel

private theorem ok_root_8_4_1 : run_root_8_4 T5_1 suffix3119 = some suffix3119 := by decide +kernel

private theorem ok_root_8_4_2 : run_root_8_4 T5_2 suffix3119 = some suffix3119 := by decide +kernel

private theorem ok_root_8_4_3 : run_root_8_4 T5_3 suffix3119 = some suffix3119 := by decide +kernel

private theorem ok_root_8_4_4 : run_root_8_4 T5_4 suffix3119 = some suffix3119 := by decide +kernel

private theorem ok_root_8_4_5 : run_root_8_4 T5_5 suffix3119 = some suffix3119 := by decide +kernel

private theorem ok_root_8_4_6 : run_root_8_4 T5_6 suffix3119 = some suffix3119 := by decide +kernel

private theorem ok_root_8_4_7 : run_root_8_4 T5_7 suffix3119 = some suffix3120 := by decide +kernel

private theorem ok_root_8_4_8 : run_root_8_4 T5_8 suffix3120 = some suffix3271 := by decide +kernel

private theorem ok_root_8_4_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.l T4_4.l T5_9.l suffix3272 = some suffix3275 := by decide +kernel

private theorem ok_root_8_4_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.l T4_4.l T5_9.r suffix3275 = some suffix3276 := by decide +kernel

private theorem ok_root_8_4_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.l T4_4.r T5_9.l suffix3276 = some suffix3276 := by decide +kernel

private theorem ok_root_8_4_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.l T4_4.r T5_9.r suffix3276 = some suffix3276 := by decide +kernel

private theorem ok_root_8_4_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.r T4_4.l T5_9.l suffix3276 = some suffix3288 := by decide +kernel

private theorem ok_root_8_4_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.r T4_4.l T5_9.r suffix3288 = some suffix3289 := by decide +kernel

private theorem ok_root_8_4_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.r T4_4.r T5_9.l suffix3289 = some suffix3290 := by decide +kernel

private theorem ok_root_8_4_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.r T4_4.r T5_9.r suffix3290 = some suffix3291 := by decide +kernel

private theorem ok_root_8_4_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.l T4_4.l T5_9.l suffix3291 = some suffix3303 := by decide +kernel

private theorem ok_root_8_4_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.l T4_4.l T5_9.r suffix3303 = some suffix3304 := by decide +kernel

private theorem ok_root_8_4_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.l T4_4.r T5_9.l suffix3304 = some suffix3305 := by decide +kernel

private theorem ok_root_8_4_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.l T4_4.r T5_9.r suffix3305 = some suffix3305 := by decide +kernel

private theorem ok_root_8_4_9_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_4.l.l T5_9.l.l suffix3306 = some suffix3339 := by decide +kernel

private theorem ok_root_8_4_9_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_4.l.l T5_9.l.r suffix3339 = some suffix3340 := by decide +kernel

private theorem ok_root_8_4_9_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_4.l.r T5_9.l.l suffix3340 = some suffix3341 := by decide +kernel

private theorem ok_root_8_4_9_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_4.l.r T5_9.l.r suffix3341 = some suffix3342 := by decide +kernel

private theorem ok_root_8_4_9_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_4.l.l T5_9.l.l suffix3342 = some suffix3375 := by decide +kernel

private theorem ok_root_8_4_9_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_4.l.l T5_9.l.r suffix3375 = some suffix3407 := by decide +kernel

private theorem ok_root_8_4_9_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_4.l.r T5_9.l.l suffix3407 = some suffix3408 := by decide +kernel

private theorem ok_root_8_4_9_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_4.l.r T5_9.l.r suffix3408 = some suffix3433 := by decide +kernel

private theorem ok_root_8_4_9_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_4.l.l T5_9.l.l suffix3433 = some suffix3466 := by decide +kernel

private theorem ok_root_8_4_9_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_4.l.l T5_9.l.r suffix3466 = some suffix3497 := by decide +kernel

private theorem ok_root_8_4_9_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_4.l.r T5_9.l.l suffix3497 = some suffix3498 := by decide +kernel

private theorem ok_root_8_4_9_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_4.l.r T5_9.l.r suffix3498 = some suffix3499 := by decide +kernel

private theorem ok_root_8_4_9_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_4.l.l T5_9.l.l suffix3499 = some suffix3532 := by decide +kernel

private theorem ok_root_8_4_9_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_4.l.l T5_9.l.r suffix3532 = some suffix3565 := by decide +kernel

private theorem ok_root_8_4_9_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_4.l.r T5_9.l.l suffix3565 = some suffix3598 := by decide +kernel

private theorem ok_root_8_4_9_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_4.l.r T5_9.l.r suffix3598 = some suffix3631 := by decide +kernel

private theorem ok_root_8_4_9_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_4.l.l T5_9.l.l suffix3631 = some suffix3632 := by decide +kernel

private theorem ok_root_8_4_9_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_4.l.l T5_9.l.r suffix3632 = some suffix3633 := by decide +kernel

private theorem ok_root_8_4_9_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_4.l.r T5_9.l.l suffix3633 = some suffix3634 := by decide +kernel

private theorem ok_root_8_4_9_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_4.l.r T5_9.l.r suffix3634 = some suffix3635 := by decide +kernel

private theorem ok_root_8_4_9_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_4.l.l T5_9.l.l suffix3635 = some suffix3636 := by decide +kernel

private theorem ok_root_8_4_9_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_4.l.l T5_9.l.r suffix3636 = some suffix3637 := by decide +kernel

private theorem ok_root_8_4_9_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_4.l.r T5_9.l.l suffix3637 = some suffix3638 := by decide +kernel

private theorem ok_root_8_4_9_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_4.l.r T5_9.l.r suffix3638 = some suffix3639 := by decide +kernel

private theorem ok_root_8_4_9_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_4.l.l T5_9.l.l suffix3639 = some suffix3640 := by decide +kernel

private theorem ok_root_8_4_9_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_4.l.l T5_9.l.r suffix3640 = some suffix3641 := by decide +kernel

private theorem ok_root_8_4_9_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_4.l.r T5_9.l.l suffix3641 = some suffix3642 := by decide +kernel

private theorem ok_root_8_4_9_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_4.l.r T5_9.l.r suffix3642 = some suffix3643 := by decide +kernel

private theorem ok_root_8_4_9_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_4.l.l T5_9.l.l suffix3643 = some suffix3676 := by decide +kernel

private theorem ok_root_8_4_9_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_4.l.l T5_9.l.r suffix3676 = some suffix3677 := by decide +kernel

private theorem ok_root_8_4_9_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_4.l.r T5_9.l.l suffix3677 = some suffix3678 := by decide +kernel

private theorem ok_root_8_4_9_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_4.l.r T5_9.l.r suffix3678 = some suffix3679 := by decide +kernel

private theorem ok_root_8_4_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.r T4_4.l T5_9.l suffix3305 = some suffix3679 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_11.r T3_8.r T4_4.l T5_9.l suffix3306 = some suffix3679
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3631)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3433)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3339)
            · exact ok_root_8_4_9_b12_b0
            · exact ok_root_8_4_9_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3341)
            · exact ok_root_8_4_9_b12_b2
            · exact ok_root_8_4_9_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3375)
            · exact ok_root_8_4_9_b12_b4
            · exact ok_root_8_4_9_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
            · exact ok_root_8_4_9_b12_b6
            · exact ok_root_8_4_9_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3466)
            · exact ok_root_8_4_9_b12_b8
            · exact ok_root_8_4_9_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3498)
            · exact ok_root_8_4_9_b12_b10
            · exact ok_root_8_4_9_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3532)
            · exact ok_root_8_4_9_b12_b12
            · exact ok_root_8_4_9_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3598)
            · exact ok_root_8_4_9_b12_b14
            · exact ok_root_8_4_9_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3639)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3632)
            · exact ok_root_8_4_9_b12_b16
            · exact ok_root_8_4_9_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3634)
            · exact ok_root_8_4_9_b12_b18
            · exact ok_root_8_4_9_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_8_4_9_b12_b20
            · exact ok_root_8_4_9_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3638)
            · exact ok_root_8_4_9_b12_b22
            · exact ok_root_8_4_9_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3640)
            · exact ok_root_8_4_9_b12_b24
            · exact ok_root_8_4_9_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3642)
            · exact ok_root_8_4_9_b12_b26
            · exact ok_root_8_4_9_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3676)
            · exact ok_root_8_4_9_b12_b28
            · exact ok_root_8_4_9_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3678)
            · exact ok_root_8_4_9_b12_b30
            · exact ok_root_8_4_9_b12_b31

private theorem ok_root_8_4_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.r T4_4.l T5_9.r suffix3679 = some suffix3695 := by decide +kernel

private theorem ok_root_8_4_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.r T4_4.r T5_9.l suffix3695 = some suffix3709 := by decide +kernel

private theorem ok_root_8_4_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.r T4_4.r T5_9.r suffix3709 = some suffix3713 := by decide +kernel

private theorem ok_root_8_4_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_11.l T3_8.l T4_4.l T5_9.l suffix3713 = some suffix3713 := by decide +kernel

private theorem ok_root_8_4_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_11.l T3_8.l T4_4.l T5_9.r suffix3713 = some suffix3713 := by decide +kernel

private theorem ok_root_8_4_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_11.l T3_8.l T4_4.r T5_9.l suffix3713 = some suffix3713 := by decide +kernel

private theorem ok_root_8_4_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_11.l T3_8.l T4_4.r T5_9.r suffix3713 = some suffix3713 := by decide +kernel

private theorem ok_root_8_4_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_11.l T3_8.r T4_4.l T5_9.l suffix3713 = some suffix3714 := by decide +kernel

private theorem ok_root_8_4_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_11.l T3_8.r T4_4.l T5_9.r suffix3714 = some suffix3714 := by decide +kernel

private theorem ok_root_8_4_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_11.l T3_8.r T4_4.r T5_9.l suffix3714 = some suffix3714 := by decide +kernel

private theorem ok_root_8_4_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_11.l T3_8.r T4_4.r T5_9.r suffix3714 = some suffix3714 := by decide +kernel

private theorem ok_root_8_4_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_11.r T3_8.l T4_4.l T5_9.l suffix3714 = some suffix3715 := by decide +kernel

private theorem ok_root_8_4_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_11.r T3_8.l T4_4.l T5_9.r suffix3715 = some suffix3715 := by decide +kernel

private theorem ok_root_8_4_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_11.r T3_8.l T4_4.r T5_9.l suffix3715 = some suffix3715 := by decide +kernel

private theorem ok_root_8_4_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_11.r T3_8.l T4_4.r T5_9.r suffix3715 = some suffix3715 := by decide +kernel

private theorem ok_root_8_4_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_11.r T3_8.r T4_4.l T5_9.l suffix3715 = some suffix3723 := by decide +kernel

private theorem ok_root_8_4_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_11.r T3_8.r T4_4.l T5_9.r suffix3723 = some suffix3724 := by decide +kernel

private theorem ok_root_8_4_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_11.r T3_8.r T4_4.r T5_9.l suffix3724 = some suffix3725 := by decide +kernel

private theorem ok_root_8_4_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_11.r T3_8.r T4_4.r T5_9.r suffix3725 = some suffix3726 := by decide +kernel

private theorem ok_root_8_4_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_11.v).add T3_8.v).add T4_4.v).add T5_9.v) T1_1 T2_11 T3_8 T4_4 T5_9 suffix3271 = some suffix3726 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_11 T3_8 T4_4 T5_9 suffix3272 = some suffix3726
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3291)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3275)
            · exact ok_root_8_4_9_b0
            · exact ok_root_8_4_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3276)
            · exact ok_root_8_4_9_b2
            · exact ok_root_8_4_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
            · exact ok_root_8_4_9_b4
            · exact ok_root_8_4_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3290)
            · exact ok_root_8_4_9_b6
            · exact ok_root_8_4_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3305)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3303)
            · exact ok_root_8_4_9_b8
            · exact ok_root_8_4_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3305)
            · exact ok_root_8_4_9_b10
            · exact ok_root_8_4_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3679)
            · exact ok_root_8_4_9_b12
            · exact ok_root_8_4_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3709)
            · exact ok_root_8_4_9_b14
            · exact ok_root_8_4_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
            · exact ok_root_8_4_9_b16
            · exact ok_root_8_4_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
            · exact ok_root_8_4_9_b18
            · exact ok_root_8_4_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
            · exact ok_root_8_4_9_b20
            · exact ok_root_8_4_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
            · exact ok_root_8_4_9_b22
            · exact ok_root_8_4_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3715)
            · exact ok_root_8_4_9_b24
            · exact ok_root_8_4_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3715)
            · exact ok_root_8_4_9_b26
            · exact ok_root_8_4_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3723)
            · exact ok_root_8_4_9_b28
            · exact ok_root_8_4_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3725)
            · exact ok_root_8_4_9_b30
            · exact ok_root_8_4_9_b31

private theorem ok_root_8_4_10 : run_root_8_4 T5_10 suffix3726 = some suffix3728 := by decide +kernel

private theorem ok_root_8_4_11 : run_root_8_4 T5_11 suffix3728 = some suffix3728 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix3119 = some suffix3728 := by
  have h12 : allH [] run_root_8_4 suffix3728 = some suffix3728 := rfl
  have h11 := prepend (f := run_root_8_4) ok_root_8_4_11 h12
  have h10 := prepend (f := run_root_8_4) ok_root_8_4_10 h11
  have h9 := prepend (f := run_root_8_4) ok_root_8_4_9 h10
  have h8 := prepend (f := run_root_8_4) ok_root_8_4_8 h9
  have h7 := prepend (f := run_root_8_4) ok_root_8_4_7 h8
  have h6 := prepend (f := run_root_8_4) ok_root_8_4_6 h7
  have h5 := prepend (f := run_root_8_4) ok_root_8_4_5 h6
  have h4 := prepend (f := run_root_8_4) ok_root_8_4_4 h5
  have h3 := prepend (f := run_root_8_4) ok_root_8_4_3 h4
  have h2 := prepend (f := run_root_8_4) ok_root_8_4_2 h3
  have h1 := prepend (f := run_root_8_4) ok_root_8_4_1 h2
  have h0 := prepend (f := run_root_8_4) ok_root_8_4_0 h1
  exact h0

private theorem ok_root_8_5 : run_root_8 T4_5 suffix3728 = some suffix3731 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix3731 = some suffix3731 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix3731 = some suffix3731 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix3731 = some suffix3731 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix3731 = some suffix3732 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix3732 = some suffix3733 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix3733 = some suffix3735 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix468 = some suffix3735 := by
  have h12 : allH [] run_root_8 suffix3735 = some suffix3735 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_11.v).add T3_9.v).add v.v) T1_1 T2_11 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix3735 = some suffix3735 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix3735 = some suffix3735 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix3735 = some suffix3737 := by decide +kernel

private noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_11.v).add T3_9.v).add T4_3.v).add v.v) T1_1 T2_11 T3_9 T4_3 v

private theorem ok_root_9_3_0 : run_root_9_3 T5_0 suffix3737 = some suffix3737 := by decide +kernel

private theorem ok_root_9_3_1 : run_root_9_3 T5_1 suffix3737 = some suffix3737 := by decide +kernel

private theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix3737 = some suffix3737 := by decide +kernel

private theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix3737 = some suffix3737 := by decide +kernel

private theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix3737 = some suffix3737 := by decide +kernel

private theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix3737 = some suffix3737 := by decide +kernel

private theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix3737 = some suffix3737 := by decide +kernel

private theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix3737 = some suffix3738 := by decide +kernel

private theorem ok_root_9_3_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.l T3_9.l T4_3.l T5_8.l suffix3739 = some suffix3739 := by decide +kernel

private theorem ok_root_9_3_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.l T3_9.l T4_3.l T5_8.r suffix3739 = some suffix3739 := by decide +kernel

private theorem ok_root_9_3_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.l T3_9.l T4_3.r T5_8.l suffix3739 = some suffix3739 := by decide +kernel

private theorem ok_root_9_3_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.l T3_9.l T4_3.r T5_8.r suffix3739 = some suffix3742 := by decide +kernel

private theorem ok_root_9_3_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.l T3_9.r T4_3.l T5_8.l suffix3742 = some suffix3742 := by decide +kernel

private theorem ok_root_9_3_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.l T3_9.r T4_3.l T5_8.r suffix3742 = some suffix3742 := by decide +kernel

private theorem ok_root_9_3_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.l T3_9.r T4_3.r T5_8.l suffix3742 = some suffix3742 := by decide +kernel

private theorem ok_root_9_3_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.l T3_9.r T4_3.r T5_8.r suffix3742 = some suffix3742 := by decide +kernel

private theorem ok_root_9_3_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.r T3_9.l T4_3.l T5_8.l suffix3742 = some suffix3747 := by decide +kernel

private theorem ok_root_9_3_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.r T3_9.l T4_3.l T5_8.r suffix3747 = some suffix3756 := by decide +kernel

private theorem ok_root_9_3_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.r T3_9.l T4_3.r T5_8.l suffix3756 = some suffix3766 := by decide +kernel

private theorem ok_root_9_3_8_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_9.l.l T4_3.r.l T5_8.r.l suffix3767 = some suffix3768 := by decide +kernel

private theorem ok_root_9_3_8_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_9.l.l T4_3.r.l T5_8.r.r suffix3768 = some suffix3769 := by decide +kernel

private theorem ok_root_9_3_8_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_9.l.l T4_3.r.r T5_8.r.l suffix3769 = some suffix3770 := by decide +kernel

private theorem ok_root_9_3_8_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_9.l.l T4_3.r.r T5_8.r.r suffix3770 = some suffix3771 := by decide +kernel

private theorem ok_root_9_3_8_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_9.l.r T4_3.r.l T5_8.r.l suffix3771 = some suffix3772 := by decide +kernel

private theorem ok_root_9_3_8_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_9.l.r T4_3.r.l T5_8.r.r suffix3772 = some suffix3773 := by decide +kernel

private theorem ok_root_9_3_8_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_9.l.r T4_3.r.r T5_8.r.l suffix3773 = some suffix3774 := by decide +kernel

private theorem ok_root_9_3_8_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_9.l.r T4_3.r.r T5_8.r.r suffix3774 = some suffix3775 := by decide +kernel

private theorem ok_root_9_3_8_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_9.l.l T4_3.r.l T5_8.r.l suffix3775 = some suffix3808 := by decide +kernel

private theorem ok_root_9_3_8_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_9.l.l T4_3.r.l T5_8.r.r suffix3808 = some suffix3841 := by decide +kernel

private theorem ok_root_9_3_8_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_9.l.l T4_3.r.r T5_8.r.l suffix3841 = some suffix3874 := by decide +kernel

private theorem ok_root_9_3_8_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_9.l.l T4_3.r.r T5_8.r.r suffix3874 = some suffix3907 := by decide +kernel

private theorem ok_root_9_3_8_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_9.l.r T4_3.r.l T5_8.r.l suffix3907 = some suffix3908 := by decide +kernel

private theorem ok_root_9_3_8_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_9.l.r T4_3.r.l T5_8.r.r suffix3908 = some suffix3909 := by decide +kernel

private theorem ok_root_9_3_8_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_9.l.r T4_3.r.r T5_8.r.l suffix3909 = some suffix3910 := by decide +kernel

private theorem ok_root_9_3_8_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_9.l.r T4_3.r.r T5_8.r.r suffix3910 = some suffix3941 := by decide +kernel

private theorem ok_root_9_3_8_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_9.l.l T4_3.r.l T5_8.r.l suffix3941 = some suffix3942 := by decide +kernel

private theorem ok_root_9_3_8_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_9.l.l T4_3.r.l T5_8.r.r suffix3942 = some suffix3943 := by decide +kernel

private theorem ok_root_9_3_8_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_9.l.l T4_3.r.r T5_8.r.l suffix3943 = some suffix3944 := by decide +kernel

private theorem ok_root_9_3_8_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_9.l.l T4_3.r.r T5_8.r.r suffix3944 = some suffix3945 := by decide +kernel

private theorem ok_root_9_3_8_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_9.l.r T4_3.r.l T5_8.r.l suffix3945 = some suffix3945 := by decide +kernel

private theorem ok_root_9_3_8_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_9.l.r T4_3.r.l T5_8.r.r suffix3945 = some suffix3945 := by decide +kernel

private theorem ok_root_9_3_8_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_9.l.r T4_3.r.r T5_8.r.l suffix3945 = some suffix3945 := by decide +kernel

private theorem ok_root_9_3_8_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_9.l.r T4_3.r.r T5_8.r.r suffix3945 = some suffix3945 := by decide +kernel

private theorem ok_root_9_3_8_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_9.l.l T4_3.r.l T5_8.r.l suffix3945 = some suffix3965 := by decide +kernel

private theorem ok_root_9_3_8_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_9.l.l T4_3.r.l T5_8.r.r suffix3965 = some suffix3988 := by decide +kernel

private theorem ok_root_9_3_8_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_9.l.l T4_3.r.r T5_8.r.l suffix3988 = some suffix4011 := by decide +kernel

private theorem ok_root_9_3_8_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_9.l.l T4_3.r.r T5_8.r.r suffix4011 = some suffix4044 := by decide +kernel

private theorem ok_root_9_3_8_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_9.l.r T4_3.r.l T5_8.r.l suffix4044 = some suffix4045 := by decide +kernel

private theorem ok_root_9_3_8_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_9.l.r T4_3.r.l T5_8.r.r suffix4045 = some suffix4046 := by decide +kernel

private theorem ok_root_9_3_8_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_9.l.r T4_3.r.r T5_8.r.l suffix4046 = some suffix4047 := by decide +kernel

private theorem ok_root_9_3_8_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_9.l.r T4_3.r.r T5_8.r.r suffix4047 = some suffix4048 := by decide +kernel

private theorem ok_root_9_3_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.r T3_9.l T4_3.r T5_8.r suffix3766 = some suffix4048 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_11.r T3_9.l T4_3.r T5_8.r suffix3767 = some suffix4048
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3941)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3771)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3768)
            · exact ok_root_9_3_8_b11_b0
            · exact ok_root_9_3_8_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
            · exact ok_root_9_3_8_b11_b2
            · exact ok_root_9_3_8_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3772)
            · exact ok_root_9_3_8_b11_b4
            · exact ok_root_9_3_8_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3774)
            · exact ok_root_9_3_8_b11_b6
            · exact ok_root_9_3_8_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3808)
            · exact ok_root_9_3_8_b11_b8
            · exact ok_root_9_3_8_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3874)
            · exact ok_root_9_3_8_b11_b10
            · exact ok_root_9_3_8_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3908)
            · exact ok_root_9_3_8_b11_b12
            · exact ok_root_9_3_8_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3910)
            · exact ok_root_9_3_8_b11_b14
            · exact ok_root_9_3_8_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3942)
            · exact ok_root_9_3_8_b11_b16
            · exact ok_root_9_3_8_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3944)
            · exact ok_root_9_3_8_b11_b18
            · exact ok_root_9_3_8_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
            · exact ok_root_9_3_8_b11_b20
            · exact ok_root_9_3_8_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
            · exact ok_root_9_3_8_b11_b22
            · exact ok_root_9_3_8_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3965)
            · exact ok_root_9_3_8_b11_b24
            · exact ok_root_9_3_8_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
            · exact ok_root_9_3_8_b11_b26
            · exact ok_root_9_3_8_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
            · exact ok_root_9_3_8_b11_b28
            · exact ok_root_9_3_8_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
            · exact ok_root_9_3_8_b11_b30
            · exact ok_root_9_3_8_b11_b31

private theorem ok_root_9_3_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.r T3_9.r T4_3.l T5_8.l suffix4048 = some suffix4048 := by decide +kernel

private theorem ok_root_9_3_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.r T3_9.r T4_3.l T5_8.r suffix4048 = some suffix4048 := by decide +kernel

private theorem ok_root_9_3_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.r T3_9.r T4_3.r T5_8.l suffix4048 = some suffix4049 := by decide +kernel

private theorem ok_root_9_3_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.r T3_9.r T4_3.r T5_8.r suffix4049 = some suffix4053 := by decide +kernel

private theorem ok_root_9_3_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.l T3_9.l T4_3.l T5_8.l suffix4053 = some suffix4053 := by decide +kernel

private theorem ok_root_9_3_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.l T3_9.l T4_3.l T5_8.r suffix4053 = some suffix4053 := by decide +kernel

private theorem ok_root_9_3_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.l T3_9.l T4_3.r T5_8.l suffix4053 = some suffix4053 := by decide +kernel

private theorem ok_root_9_3_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.l T3_9.l T4_3.r T5_8.r suffix4053 = some suffix4053 := by decide +kernel

private theorem ok_root_9_3_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.l T3_9.r T4_3.l T5_8.l suffix4053 = some suffix4053 := by decide +kernel

private theorem ok_root_9_3_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.l T3_9.r T4_3.l T5_8.r suffix4053 = some suffix4053 := by decide +kernel

private theorem ok_root_9_3_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.l T3_9.r T4_3.r T5_8.l suffix4053 = some suffix4053 := by decide +kernel

private theorem ok_root_9_3_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.l T3_9.r T4_3.r T5_8.r suffix4053 = some suffix4053 := by decide +kernel

private theorem ok_root_9_3_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.r T3_9.l T4_3.l T5_8.l suffix4053 = some suffix4053 := by decide +kernel

private theorem ok_root_9_3_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.r T3_9.l T4_3.l T5_8.r suffix4053 = some suffix4054 := by decide +kernel

private theorem ok_root_9_3_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.r T3_9.l T4_3.r T5_8.l suffix4054 = some suffix4055 := by decide +kernel

private theorem ok_root_9_3_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.r T3_9.l T4_3.r T5_8.r suffix4055 = some suffix4061 := by decide +kernel

private theorem ok_root_9_3_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.r T3_9.r T4_3.l T5_8.l suffix4061 = some suffix4061 := by decide +kernel

private theorem ok_root_9_3_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.r T3_9.r T4_3.l T5_8.r suffix4061 = some suffix4061 := by decide +kernel

private theorem ok_root_9_3_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.r T3_9.r T4_3.r T5_8.l suffix4061 = some suffix4061 := by decide +kernel

private theorem ok_root_9_3_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.r T3_9.r T4_3.r T5_8.r suffix4061 = some suffix4061 := by decide +kernel

private theorem ok_root_9_3_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_11.v).add T3_9.v).add T4_3.v).add T5_8.v) T1_1 T2_11 T3_9 T4_3 T5_8 suffix3738 = some suffix4061 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_11 T3_9 T4_3 T5_8 suffix3739 = some suffix4061
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3742)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3742)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3739)
            · exact ok_root_9_3_8_b0
            · exact ok_root_9_3_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3739)
            · exact ok_root_9_3_8_b2
            · exact ok_root_9_3_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3742)
            · exact ok_root_9_3_8_b4
            · exact ok_root_9_3_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3742)
            · exact ok_root_9_3_8_b6
            · exact ok_root_9_3_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3747)
            · exact ok_root_9_3_8_b8
            · exact ok_root_9_3_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3766)
            · exact ok_root_9_3_8_b10
            · exact ok_root_9_3_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
            · exact ok_root_9_3_8_b12
            · exact ok_root_9_3_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4049)
            · exact ok_root_9_3_8_b14
            · exact ok_root_9_3_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
            · exact ok_root_9_3_8_b16
            · exact ok_root_9_3_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
            · exact ok_root_9_3_8_b18
            · exact ok_root_9_3_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
            · exact ok_root_9_3_8_b20
            · exact ok_root_9_3_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
            · exact ok_root_9_3_8_b22
            · exact ok_root_9_3_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
            · exact ok_root_9_3_8_b24
            · exact ok_root_9_3_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
            · exact ok_root_9_3_8_b26
            · exact ok_root_9_3_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4061)
            · exact ok_root_9_3_8_b28
            · exact ok_root_9_3_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4061)
            · exact ok_root_9_3_8_b30
            · exact ok_root_9_3_8_b31

private theorem ok_root_9_3_9 : run_root_9_3 T5_9 suffix4061 = some suffix4183 := by decide +kernel

private theorem ok_root_9_3_10 : run_root_9_3 T5_10 suffix4183 = some suffix4183 := by decide +kernel

private theorem ok_root_9_3_11 : run_root_9_3 T5_11 suffix4183 = some suffix4183 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix3737 = some suffix4183 := by
  have h12 : allH [] run_root_9_3 suffix4183 = some suffix4183 := rfl
  have h11 := prepend (f := run_root_9_3) ok_root_9_3_11 h12
  have h10 := prepend (f := run_root_9_3) ok_root_9_3_10 h11
  have h9 := prepend (f := run_root_9_3) ok_root_9_3_9 h10
  have h8 := prepend (f := run_root_9_3) ok_root_9_3_8 h9
  have h7 := prepend (f := run_root_9_3) ok_root_9_3_7 h8
  have h6 := prepend (f := run_root_9_3) ok_root_9_3_6 h7
  have h5 := prepend (f := run_root_9_3) ok_root_9_3_5 h6
  have h4 := prepend (f := run_root_9_3) ok_root_9_3_4 h5
  have h3 := prepend (f := run_root_9_3) ok_root_9_3_3 h4
  have h2 := prepend (f := run_root_9_3) ok_root_9_3_2 h3
  have h1 := prepend (f := run_root_9_3) ok_root_9_3_1 h2
  have h0 := prepend (f := run_root_9_3) ok_root_9_3_0 h1
  exact h0

private noncomputable def run_root_9_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_11.v).add T3_9.v).add T4_4.v).add v.v) T1_1 T2_11 T3_9 T4_4 v

private theorem ok_root_9_4_0 : run_root_9_4 T5_0 suffix4183 = some suffix4183 := by decide +kernel

private theorem ok_root_9_4_1 : run_root_9_4 T5_1 suffix4183 = some suffix4183 := by decide +kernel

private theorem ok_root_9_4_2 : run_root_9_4 T5_2 suffix4183 = some suffix4183 := by decide +kernel

private theorem ok_root_9_4_3 : run_root_9_4 T5_3 suffix4183 = some suffix4183 := by decide +kernel

private theorem ok_root_9_4_4 : run_root_9_4 T5_4 suffix4183 = some suffix4183 := by decide +kernel

private theorem ok_root_9_4_5 : run_root_9_4 T5_5 suffix4183 = some suffix4183 := by decide +kernel

private theorem ok_root_9_4_6 : run_root_9_4 T5_6 suffix4183 = some suffix4183 := by decide +kernel

private theorem ok_root_9_4_7 : run_root_9_4 T5_7 suffix4183 = some suffix4183 := by decide +kernel

private theorem ok_root_9_4_8 : run_root_9_4 T5_8 suffix4183 = some suffix4391 := by decide +kernel

private theorem ok_root_9_4_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_11.l T3_9.l T4_4.l T5_9.l suffix4392 = some suffix4393 := by decide +kernel

private theorem ok_root_9_4_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_11.l T3_9.l T4_4.l T5_9.r suffix4393 = some suffix4394 := by decide +kernel

private theorem ok_root_9_4_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_11.l T3_9.l T4_4.r T5_9.l suffix4394 = some suffix4395 := by decide +kernel

private theorem ok_root_9_4_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_11.l T3_9.l T4_4.r T5_9.r suffix4395 = some suffix4396 := by decide +kernel

private theorem ok_root_9_4_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_11.l T3_9.r T4_4.l T5_9.l suffix4396 = some suffix4396 := by decide +kernel

private theorem ok_root_9_4_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_11.l T3_9.r T4_4.l T5_9.r suffix4396 = some suffix4396 := by decide +kernel

private theorem ok_root_9_4_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_11.l T3_9.r T4_4.r T5_9.l suffix4396 = some suffix4396 := by decide +kernel

private theorem ok_root_9_4_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_11.l T3_9.r T4_4.r T5_9.r suffix4396 = some suffix4396 := by decide +kernel

private theorem ok_root_9_4_9_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_9.l.l T4_4.l.l T5_9.l.l suffix4397 = some suffix4429 := by decide +kernel

private theorem ok_root_9_4_9_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_9.l.l T4_4.l.l T5_9.l.r suffix4429 = some suffix4430 := by decide +kernel

private theorem ok_root_9_4_9_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_9.l.l T4_4.l.r T5_9.l.l suffix4430 = some suffix4431 := by decide +kernel

private theorem ok_root_9_4_9_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_9.l.l T4_4.l.r T5_9.l.r suffix4431 = some suffix4432 := by decide +kernel

private theorem ok_root_9_4_9_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_9.l.r T4_4.l.l T5_9.l.l suffix4432 = some suffix4433 := by decide +kernel

private theorem ok_root_9_4_9_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_9.l.r T4_4.l.l T5_9.l.r suffix4433 = some suffix4434 := by decide +kernel

private theorem ok_root_9_4_9_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_9.l.r T4_4.l.r T5_9.l.l suffix4434 = some suffix4435 := by decide +kernel

private theorem ok_root_9_4_9_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_9.l.r T4_4.l.r T5_9.l.r suffix4435 = some suffix4436 := by decide +kernel

private theorem ok_root_9_4_9_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.r T3_9.l.l T4_4.l.l T5_9.l.l suffix4436 = some suffix4469 := by decide +kernel

private theorem ok_root_9_4_9_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.r T3_9.l.l T4_4.l.l T5_9.l.r suffix4469 = some suffix4502 := by decide +kernel

private theorem ok_root_9_4_9_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.r T3_9.l.l T4_4.l.r T5_9.l.l suffix4502 = some suffix4535 := by decide +kernel

private theorem ok_root_9_4_9_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.r T3_9.l.l T4_4.l.r T5_9.l.r suffix4535 = some suffix4568 := by decide +kernel

private theorem ok_root_9_4_9_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.r T3_9.l.r T4_4.l.l T5_9.l.l suffix4568 = some suffix4601 := by decide +kernel

private theorem ok_root_9_4_9_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.r T3_9.l.r T4_4.l.l T5_9.l.r suffix4601 = some suffix4632 := by decide +kernel

private theorem ok_root_9_4_9_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.r T3_9.l.r T4_4.l.r T5_9.l.l suffix4632 = some suffix4665 := by decide +kernel

private theorem ok_root_9_4_9_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.r T3_9.l.r T4_4.l.r T5_9.l.r suffix4665 = some suffix4698 := by decide +kernel

private theorem ok_root_9_4_9_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.l T3_9.l.l T4_4.l.l T5_9.l.l suffix4698 = some suffix4699 := by decide +kernel

private theorem ok_root_9_4_9_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.l T3_9.l.l T4_4.l.l T5_9.l.r suffix4699 = some suffix4700 := by decide +kernel

private theorem ok_root_9_4_9_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.l T3_9.l.l T4_4.l.r T5_9.l.l suffix4700 = some suffix4701 := by decide +kernel

private theorem ok_root_9_4_9_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.l T3_9.l.l T4_4.l.r T5_9.l.r suffix4701 = some suffix4702 := by decide +kernel

private theorem ok_root_9_4_9_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.l T3_9.l.r T4_4.l.l T5_9.l.l suffix4702 = some suffix4703 := by decide +kernel

private theorem ok_root_9_4_9_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.l T3_9.l.r T4_4.l.l T5_9.l.r suffix4703 = some suffix4703 := by decide +kernel

private theorem ok_root_9_4_9_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.l T3_9.l.r T4_4.l.r T5_9.l.l suffix4703 = some suffix4704 := by decide +kernel

private theorem ok_root_9_4_9_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.l T3_9.l.r T4_4.l.r T5_9.l.r suffix4704 = some suffix4705 := by decide +kernel

private theorem ok_root_9_4_9_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.r T3_9.l.l T4_4.l.l T5_9.l.l suffix4705 = some suffix4738 := by decide +kernel

private theorem ok_root_9_4_9_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.r T3_9.l.l T4_4.l.l T5_9.l.r suffix4738 = some suffix4739 := by decide +kernel

private theorem ok_root_9_4_9_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.r T3_9.l.l T4_4.l.r T5_9.l.l suffix4739 = some suffix4740 := by decide +kernel

private theorem ok_root_9_4_9_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.r T3_9.l.l T4_4.l.r T5_9.l.r suffix4740 = some suffix4741 := by decide +kernel

private theorem ok_root_9_4_9_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.r T3_9.l.r T4_4.l.l T5_9.l.l suffix4741 = some suffix4742 := by decide +kernel

private theorem ok_root_9_4_9_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.r T3_9.l.r T4_4.l.l T5_9.l.r suffix4742 = some suffix4743 := by decide +kernel

private theorem ok_root_9_4_9_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_11.r.r T3_9.l.r T4_4.l.r T5_9.l.l suffix4743 = some suffix4744 := by decide +kernel

private theorem ok_root_9_4_9_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_11.r.r T3_9.l.r T4_4.l.r T5_9.l.r suffix4744 = some suffix4745 := by decide +kernel

private theorem ok_root_9_4_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_11.r T3_9.l T4_4.l T5_9.l suffix4396 = some suffix4745 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_11.r T3_9.l T4_4.l T5_9.l suffix4397 = some suffix4745
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4436)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4429)
            · exact ok_root_9_4_9_b8_b0
            · exact ok_root_9_4_9_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4431)
            · exact ok_root_9_4_9_b8_b2
            · exact ok_root_9_4_9_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4433)
            · exact ok_root_9_4_9_b8_b4
            · exact ok_root_9_4_9_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4435)
            · exact ok_root_9_4_9_b8_b6
            · exact ok_root_9_4_9_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4469)
            · exact ok_root_9_4_9_b8_b8
            · exact ok_root_9_4_9_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4535)
            · exact ok_root_9_4_9_b8_b10
            · exact ok_root_9_4_9_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4601)
            · exact ok_root_9_4_9_b8_b12
            · exact ok_root_9_4_9_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4665)
            · exact ok_root_9_4_9_b8_b14
            · exact ok_root_9_4_9_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4705)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4702)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4699)
            · exact ok_root_9_4_9_b8_b16
            · exact ok_root_9_4_9_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4701)
            · exact ok_root_9_4_9_b8_b18
            · exact ok_root_9_4_9_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4703)
            · exact ok_root_9_4_9_b8_b20
            · exact ok_root_9_4_9_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4704)
            · exact ok_root_9_4_9_b8_b22
            · exact ok_root_9_4_9_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4741)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4738)
            · exact ok_root_9_4_9_b8_b24
            · exact ok_root_9_4_9_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4740)
            · exact ok_root_9_4_9_b8_b26
            · exact ok_root_9_4_9_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4742)
            · exact ok_root_9_4_9_b8_b28
            · exact ok_root_9_4_9_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4744)
            · exact ok_root_9_4_9_b8_b30
            · exact ok_root_9_4_9_b8_b31

private theorem ok_root_9_4_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_11.r T3_9.l T4_4.l T5_9.r suffix4745 = some suffix4761 := by decide +kernel

private theorem ok_root_9_4_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_11.r T3_9.l T4_4.r T5_9.l suffix4761 = some suffix4884 := by decide +kernel

private theorem ok_root_9_4_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_11.r T3_9.l T4_4.r T5_9.r suffix4884 = some suffix4927 := by decide +kernel

private theorem ok_root_9_4_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_11.r T3_9.r T4_4.l T5_9.l suffix4927 = some suffix4940 := by decide +kernel

private theorem ok_root_9_4_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_11.r T3_9.r T4_4.l T5_9.r suffix4940 = some suffix4944 := by decide +kernel

private theorem ok_root_9_4_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_11.r T3_9.r T4_4.r T5_9.l suffix4944 = some suffix4953 := by decide +kernel

private theorem ok_root_9_4_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_11.r T3_9.r T4_4.r T5_9.r suffix4953 = some suffix4960 := by decide +kernel

private theorem ok_root_9_4_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_11.l T3_9.l T4_4.l T5_9.l suffix4960 = some suffix4960 := by decide +kernel

private theorem ok_root_9_4_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_11.l T3_9.l T4_4.l T5_9.r suffix4960 = some suffix4960 := by decide +kernel

private theorem ok_root_9_4_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_11.l T3_9.l T4_4.r T5_9.l suffix4960 = some suffix4960 := by decide +kernel

private theorem ok_root_9_4_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_11.l T3_9.l T4_4.r T5_9.r suffix4960 = some suffix4960 := by decide +kernel

private theorem ok_root_9_4_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_11.l T3_9.r T4_4.l T5_9.l suffix4960 = some suffix4960 := by decide +kernel

private theorem ok_root_9_4_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_11.l T3_9.r T4_4.l T5_9.r suffix4960 = some suffix4960 := by decide +kernel

private theorem ok_root_9_4_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_11.l T3_9.r T4_4.r T5_9.l suffix4960 = some suffix4960 := by decide +kernel

private theorem ok_root_9_4_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_11.l T3_9.r T4_4.r T5_9.r suffix4960 = some suffix4960 := by decide +kernel

private theorem ok_root_9_4_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_11.r T3_9.l T4_4.l T5_9.l suffix4960 = some suffix4969 := by decide +kernel

private theorem ok_root_9_4_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_11.r T3_9.l T4_4.l T5_9.r suffix4969 = some suffix4970 := by decide +kernel

private theorem ok_root_9_4_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_11.r T3_9.l T4_4.r T5_9.l suffix4970 = some suffix4971 := by decide +kernel

private theorem ok_root_9_4_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_11.r T3_9.l T4_4.r T5_9.r suffix4971 = some suffix4972 := by decide +kernel

private theorem ok_root_9_4_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_11.r T3_9.r T4_4.l T5_9.l suffix4972 = some suffix4973 := by decide +kernel

private theorem ok_root_9_4_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_11.r T3_9.r T4_4.l T5_9.r suffix4973 = some suffix4973 := by decide +kernel

private theorem ok_root_9_4_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_11.r T3_9.r T4_4.r T5_9.l suffix4973 = some suffix4974 := by decide +kernel

private theorem ok_root_9_4_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_11.r T3_9.r T4_4.r T5_9.r suffix4974 = some suffix4975 := by decide +kernel

private theorem ok_root_9_4_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_11.v).add T3_9.v).add T4_4.v).add T5_9.v) T1_1 T2_11 T3_9 T4_4 T5_9 suffix4391 = some suffix4975 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_11 T3_9 T4_4 T5_9 suffix4392 = some suffix4975
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4393)
            · exact ok_root_9_4_9_b0
            · exact ok_root_9_4_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4395)
            · exact ok_root_9_4_9_b2
            · exact ok_root_9_4_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
            · exact ok_root_9_4_9_b4
            · exact ok_root_9_4_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
            · exact ok_root_9_4_9_b6
            · exact ok_root_9_4_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4745)
            · exact ok_root_9_4_9_b8
            · exact ok_root_9_4_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4884)
            · exact ok_root_9_4_9_b10
            · exact ok_root_9_4_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4940)
            · exact ok_root_9_4_9_b12
            · exact ok_root_9_4_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4953)
            · exact ok_root_9_4_9_b14
            · exact ok_root_9_4_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
            · exact ok_root_9_4_9_b16
            · exact ok_root_9_4_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
            · exact ok_root_9_4_9_b18
            · exact ok_root_9_4_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
            · exact ok_root_9_4_9_b20
            · exact ok_root_9_4_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
            · exact ok_root_9_4_9_b22
            · exact ok_root_9_4_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4972)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4969)
            · exact ok_root_9_4_9_b24
            · exact ok_root_9_4_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4971)
            · exact ok_root_9_4_9_b26
            · exact ok_root_9_4_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4973)
            · exact ok_root_9_4_9_b28
            · exact ok_root_9_4_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
            · exact ok_root_9_4_9_b30
            · exact ok_root_9_4_9_b31

private theorem ok_root_9_4_10 : run_root_9_4 T5_10 suffix4975 = some suffix4979 := by decide +kernel

private theorem ok_root_9_4_11 : run_root_9_4 T5_11 suffix4979 = some suffix4979 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix4183 = some suffix4979 := by
  have h12 : allH [] run_root_9_4 suffix4979 = some suffix4979 := rfl
  have h11 := prepend (f := run_root_9_4) ok_root_9_4_11 h12
  have h10 := prepend (f := run_root_9_4) ok_root_9_4_10 h11
  have h9 := prepend (f := run_root_9_4) ok_root_9_4_9 h10
  have h8 := prepend (f := run_root_9_4) ok_root_9_4_8 h9
  have h7 := prepend (f := run_root_9_4) ok_root_9_4_7 h8
  have h6 := prepend (f := run_root_9_4) ok_root_9_4_6 h7
  have h5 := prepend (f := run_root_9_4) ok_root_9_4_5 h6
  have h4 := prepend (f := run_root_9_4) ok_root_9_4_4 h5
  have h3 := prepend (f := run_root_9_4) ok_root_9_4_3 h4
  have h2 := prepend (f := run_root_9_4) ok_root_9_4_2 h3
  have h1 := prepend (f := run_root_9_4) ok_root_9_4_1 h2
  have h0 := prepend (f := run_root_9_4) ok_root_9_4_0 h1
  exact h0

private theorem ok_root_9_5 : run_root_9 T4_5 suffix4979 = some suffix4987 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix4987 = some suffix4987 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3735 = some suffix4987 := by
  have h12 : allH [] run_root_9 suffix4987 = some suffix4987 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix4987 = some suffix4998 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4998 = some suffix5003 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_11.v) T1_1 T2_11 L3 L4 L5 suffix0 = some suffix5003 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_11

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_1_11 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_11 L3 L4 L5 hs_1_11 = true := by
  rw [Replay01_11.original]
  exact Replay01_11.checked
#print axioms sub2_1_11
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_1_11 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
